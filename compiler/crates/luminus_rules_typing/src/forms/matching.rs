//! The rule of a `match`, and of the statement of a sequence that takes a
//! value apart (`language/syntax.md`, `match`; Blocks, Patterns in a
//! binding).
//!
//! The rules' `match` refines. For each constructor the indices of the
//! type of the scrutinee are unified with those the constructor fixes,
//! then the scrutinee with the constructor over its fields (`unify.rs`):
//! a constructor that does not fit needs no branch, nor one that fits
//! and is never built (`language/theory.md`, Rules, rule 5), which is
//! how a `match` with no branch refutes a value of a record that holds
//! itself; the branch of one that fits is checked with the variables the unification defined
//! in force (`luminus_values`, `readings.rs`, Refinements), against the motive at the
//! constructor. Where an equation of the indices is left, the
//! constructor is not known to have the type of the scrutinee: the two
//! are not compared, and the branch is checked against the motive at the
//! scrutinee itself.
//!
//! Nothing is compiled to a recursor. A kernel that has only `casesOn`
//! (Lean 4) is shown the same refinement as proofs: an `Eq.rec` for each
//! variable defined, a `noConfusion` for each constructor ruled out, and
//! every local whose type names an index abstracted in the motive, so a
//! `match` grows by the equations solved and by the context. Rocq's
//! `Case` keeps the refinement in the return clause alone
//! (`kernel/typeops.ml`, `check_branch_types`), and leaves the same
//! proofs to whoever writes the term. Here the unification is a rule: it
//! has no search, each of its steps is an equivalence, and every driver
//! takes it.
//!
//! **The default branch.** A `match` may hold one branch for every
//! constructor that has none of its own. It binds nothing and refines
//! nothing: it is checked once, against the motive at the scrutinee. So
//! a `match` of three branches over a type of thousands of constructors
//! costs three unifications, where one branch for each constructor would
//! cost thousands (Lean 4 came to a sparse `casesOn` for this, PR
//! #10823, written out again for its kernel). With a default no
//! constructor lacks a branch, so none is asked whether it fits.
//!
//! **A branch for a constructor that does not fit** is accepted and is
//! no code: it is checked as a branch where code runs, with its fields as
//! variables and nothing refined, against the motive at the constructor,
//! or at the scrutinee where the constructor is of another type, and it
//! never returns, since no value reaches it. So the type of a branch is
//! the motive at its constructor whether or not a value reaches it, as in
//! Rocq (`check_branch_types`) and Lean's `casesOn`: a `match` on a name of
//! known value types its branches as a `match` on a variable does. So a call that is no term stands in it as in any branch,
//! a value used once is used at most once in it, and what it leaves owes
//! nothing and joins no other branch (`language/syntax.md`, Match).
//!
//! **The hypotheses of a branch.** A branch binds its fields, then one
//! erased variable for each equation its unification left, of type
//! `Equal(T, left, right)`: the scrutinee against the constructor is the
//! last equation, so it is among them where the scrutinee is no variable
//! the branch could define. An equation whose two sides have two types is
//! no hypothesis. A branch for a constructor that does not fit binds the
//! equations its unification began with, which contradict, or none where
//! it states none: a term typed where its scrutinee is a variable stays
//! typed under a refinement of the variable, which makes a branch that
//! stated none one that does not fit, as the solution of an unknown made
//! outside a `match` is read inside one of its branches. Fewer hypotheses
//! in a branch no value reaches prove less. The term
//! states the type of each hypothesis, since the rules reach `Equal` only
//! through a mention; the rule checks that what is stated is the known
//! `Equal` at the type and the sides of its own equation, so a term binds
//! no hypothesis the unification does not give. Which equations those
//! are is one function (`bound_equations`), which the probe gives whoever
//! writes a branch (`typing/search.rs`).
//!
//! **Taking apart in a sequence.** `pattern = e else { ... };` is a
//! `match` whose branch for the pattern is the rest of the block: one
//! case of the core, whose rest is that branch (`luminus_terms`,
//! `Case`). Its statement binds the fields as names of the sequence and
//! leaves the refinement in force to the end of the sequence, so a block
//! of many such statements is one frame and one level of nesting. The
//! statement has a motive as a `match` has, a type under one name, the
//! value taken apart: the type expected of the sequence where the
//! statement stands is the motive at the value, each other branch is
//! checked against the motive at its constructor, and the statements
//! after it against the motive at the constructor it takes, over the
//! names it binds (at the value, where an equation of the indices is
//! left). So the sequence carries the type expected of what follows,
//! which each such statement may change (`Sequence::continues_at`), and
//! the sequence whole has the type expected where it began. This is the
//! nested reading, `match` in `match`, kept flat: each statement checks
//! the type expected where it stands, and what follows it holds its
//! own. A sequence whose case has a rest is checked against a type and
//! never has its type found.
//!
//! **As a value.** Each rule is a value its driver advances (`call.rs`,
//! the top). A `match` asks its motive (`AskingMotive`), a statement the
//! motive it states (`AskingStated`), each under the one name of the
//! motive and each answered by a `Motive`; then both are one `Split`: each
//! constructor in turn, each hypothesis of its branch where nothing is
//! counted (`AskingHypothesis`), then the branch (`AskingBranch`), whose
//! step holds the refinement of the constructor in force while the
//! driver walks it and whose answer ends it, then the default branch.
//! What follows is the rule's (`SplitKind`): a `match` asks what a class
//! of a quotient owes and answers itself typed (`MatchEnds`); a statement
//! binds the rest of its sequence (`Rest`), its steps given the
//! sequence they write.
//!
//! Time: one unification for each constructor that has a branch, and for
//! each constructor where there is no default; beside it O(the fields)
//! for a branch, and for a constructor that fits with no branch the
//! walk of rule 5 over its fields (`luminus_rules_conversion/src/built.rs`).
//! Space: the fields of each branch.

use crate::kernel::scope::ScopeForRules;
use crate::kernel::typed::TypedForRules;
use crate::kernel::typed::TypedPartsForRules;
use crate::kernel::types::TypesForRules;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::BuiltForRules;
use luminus_rules_conversion::rules_only::CastForRules;
use luminus_rules_conversion::rules_only::ConstructorsForRules;
use luminus_rules_conversion::rules_only::EqualityForRules;
use luminus_rules_conversion::rules_only::KnownForRules;
use luminus_rules_conversion::rules_only::MentionsForRules;
use luminus_rules_conversion::rules_only::QuestionsForRules;
use luminus_rules_conversion::rules_only::RefiningForRules;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_rules_conversion::rules_only::UndecidedForRules;
use luminus_rules_conversion::rules_only::ValuesOfForRules;
use luminus_rules_use_count::layer::{HoldsCountKept, HoldsCounting};
use luminus_rules_use_count::rules_only::LogForRules;
use luminus_terms::ConstructorNumber;
use luminus_terms::{Branch, Class, Declaration, Known, Name, Read, Term, Variable};

use crate::evaluate::Arm;
use crate::kernel::layer::Typing;
use crate::kernel::scope::StatementAt;
use crate::kernel::steps::in_attempt::InAttempt;
use crate::kernel::steps::waiting::Compared;
use crate::kernel::steps::waiting::GoesOn;
use crate::kernel::steps::waiting::Next;
use crate::kernel::steps::waiting::Waiting;
use crate::kernel::typed::{Expected, Typed};
use crate::value::{Environment, Frame, Local, Mention, Refinement, RigidNode, Value};
use luminus_rules_block_in_work::builder::Fresh;
use luminus_rules_block_in_work::run::Rule;
use luminus_rules_block_in_work::run::refusal;
use luminus_rules_block_in_work::run::{Refusal, Wrong};
use luminus_rules_conversion::built::Built;
use luminus_rules_conversion::constructors::Fitted;
use luminus_rules_conversion::layer::Aside;
use luminus_rules_conversion::mentions::{Mentions, Met, Walk};
use luminus_rules_conversion::telescope::Telescope;
use luminus_rules_conversion::undecided::Conversion;
use luminus_rules_conversion::unify::Equation;
use luminus_rules_use_count::log::{InCell, Obligation, Subject, SubjectKind};

/// A branch a rule asks its driver to check.
#[derive(Debug)]
pub struct Offer<'a> {
    /// The constructor of the branch, or the default branch.
    pub arm: Arm,
    /// The environment of the branch: its fields, then its hypotheses,
    /// inside that of the `match`.
    pub(crate) inside: Environment,
    /// The fields the branch binds, each a variable, or what the
    /// unification defined it as.
    pub fields: &'a [Local],
    /// The hypotheses the branch binds after its fields, each a
    /// variable whose type is an `Equal`: one for each equation the
    /// unification left, or, for a constructor that does not fit, for
    /// each equation it began with.
    pub hypotheses: &'a [Local],
    /// The type the branch has.
    pub expected: Expected,
    /// Whether the constructor does not fit, so that the branch is no
    /// code.
    pub dead: bool,
    /// The scrutinee, to the default branch: the branch does not take it
    /// apart, so the use the `match` made of it is the branch's to make
    /// (`default_begins`). None to the branch of a constructor.
    pub given_back: Option<Typed<luminus_terms::Inferable>>,
}

/// The motive a driver answers for a `match`: the type expected of it,
/// whatever the scrutinee, or a family typed under the variable the
/// rule gave.
#[derive(Debug)]
pub enum Motive {
    Constant(Expected),
    Family(Typed),
}

impl Motive {
    /// The type the motive gives where the value taken apart is `at`,
    /// in the environment of the rule.
    ///
    /// # Errors
    ///
    /// What reading the family refuses.
    fn at<'s>(
        &self,
        check: &mut Typing<'_, 's>,
        environment: Environment,
        at: Value,
    ) -> Rule<Value> {
        match self {
            Motive::Constant(expected) => Ok(expected.type_()),
            Motive::Family(family) => Ok(check.under(family.term(), environment, at)?),
        }
    }
}

/// A branch a driver answers: the names of its fields, and its body,
/// typed at the type the branch has.
#[derive(Debug)]
pub struct BranchPart {
    pub names: Vec<Option<Name>>,
    pub body: Typed,
}

/// The binders a rule that writes opened for a branch, and the type of
/// each hypothesis written.
#[derive(Default)]
struct Opened {
    variables: Vec<Variable>,
    hypotheses: Vec<Term>,
}

/// A hypothesis a rule asks its driver the stated type of.
#[derive(Debug)]
pub struct Hypothesis<'a> {
    /// The branch it is of.
    pub(crate) arm: Arm,
    /// Its number among the hypotheses of the branch.
    pub(crate) position: usize,
    /// What it says.
    pub stated: Stated<'a>,
    /// The environment of the names the branch binds before it.
    pub(crate) inside: Environment,
}

/// What a hypothesis of a branch says.
#[derive(Debug)]
pub enum Stated<'a> {
    /// Of a branch of a constructor: the two values are equal, each with
    /// its type, `Equal(left, right)`.
    Equation(&'a Equation),
    /// Of the default branch: the scrutinee is no value of a constructor
    /// that has a branch of its own, `function (fields, Equal(scrutinee,
    /// .C(fields))) -> Empty`, of the tuples of the indices and the value
    /// where the type has an index.
    Excluded(Exclusion),
}

/// That the scrutinee of a default branch is no value of a constructor
/// (`Stated::Excluded`): read by `Check::excluded_fields` and
/// `Check::excluded_value`.
#[derive(Clone, Copy, Debug)]
pub struct Exclusion {
    former: RigidNode,
    constructor: Mention,
    pub scrutinee: Value,
    pub scrutinee_type: Value,
}

/// Of an exclusion of a `type` with an index: the binders of the indices
/// of its former, its parameters given, and the indices of the type of
/// the scrutinee.
type IndexedExclusion = (Telescope, Vec<Value>);

/// A statement that took a value apart, until the end of its sequence
/// (`Check::take_ends`): the refinement in force before it, and where
/// what its other branches hold that may not end begins among the
/// holdings of branches (`Recursion::branch_held`).
#[derive(Debug)]
#[must_use]
pub(crate) struct Taking {
    before: Option<Refinement>,
    held_before: usize,
}

/// What a rule does with a constructor of a split.
enum Entry {
    /// It does not fit and has no branch.
    Omitted,
    /// It fits and has no branch.
    Missing,
    /// Its branch is entered, with the equations its hypotheses may
    /// state.
    Branch(Entering, Vec<Equation>),
}

/// The `match` before its branches: the rule asks the motive under one
/// binder of the type of the scrutinee, whose position is entered
/// (`Check::eliminate`).
#[must_use]
pub struct AskingMotive {
    split: Box<Split<()>>,
    inside: Environment,
    variable: Local,
    motive_variable: Option<Variable>,
}

/// A statement that takes a value apart, before its other branches: the
/// rule asks its motive under one binder of the type of the value, whose
/// position is entered (`Check::take_statement`).
#[must_use]
pub struct AskingStated {
    split: Box<Split<Stating>>,
    inside: Environment,
    variable: Local,
    motive_variable: Option<Variable>,
}

/// What a statement that takes a value apart holds before its motive is
/// taken: the type expected of its sequence where it stands, which the
/// motive at the value is to fit, where the statement stands, and the
/// value as a subject of the count.
struct Stating {
    constructor: ConstructorNumber,
    expected: Expected,
    at: StatementAt,
    subject: Subject,
}

/// Where a statement that takes a value apart waits: the motive at the
/// value against the type expected of its sequence, the motive, and the
/// motive written, and the variable the motive is under.
pub struct StatedWaits {
    split: Box<Split<Stating>>,
    motive: StatedMotive,
}

/// The motive of a statement, as `Split::stated_holds` takes it.
struct StatedMotive {
    motive: Motive,
    written: Option<Branch>,
    variable: Local,
}

/// The branches of a `match`, or the other branches of a statement that
/// takes a value apart, in work: each constructor asked in turn, then the
/// default branch, each with its hypotheses and its body. `K` is the
/// rule (`OfMatch`, `OfTake`), which says the type a branch has and what
/// the rule does once each branch is checked.
pub struct Split<K> {
    /// The node of the rule, where it writes its branches; none for the
    /// branches of a statement in a sequence that writes nothing.
    node: Option<Fresh>,
    environment: Environment,
    scrutinee_type: Value,
    scrutinee: Value,
    scrutinee_term: luminus_terms::Inferable,
    /// Whether the scrutinee is the value in a cell read for its tag,
    /// read off its term where the rule begins.
    in_cell: InCell,
    /// The scrutinee as a subject of the count.
    taken: Option<u32>,
    former: RigidNode,
    constructors: Vec<Mention>,
    own: Vec<ConstructorNumber>,
    default: bool,
    /// The constructor a statement takes the value apart by: the rest
    /// of its sequence is its branch.
    but: Option<ConstructorNumber>,
    /// The constructors asked in turn, and how many were; one past them
    /// is the default branch.
    numbers: Vec<ConstructorNumber>,
    next: usize,
    written: Vec<(ConstructorNumber, Branch)>,
    otherwise: Option<Branch>,
    fitting: usize,
    kind: K,
}

/// A branch being entered: its arm, the refinement in force before it,
/// which its end puts back, what it binds, and the value the type it has
/// is read at.
struct Entering {
    arm: Arm,
    before: Option<Refinement>,
    fields: Vec<Local>,
    hypotheses: Vec<Local>,
    inside: Environment,
    at: Value,
    dead: bool,
}

/// A branch whose hypotheses are asked in turn: in a frame after
/// `offset` names, its fields.
struct Binding {
    entering: Entering,
    says: Says,
    frame: Frame,
    offset: u32,
}

/// What each hypothesis of a branch says.
enum Says {
    /// Of the branch of a constructor: the equations its unification
    /// left.
    Equations(Vec<Equation>),
    /// Of the default branch: each constructor with a branch of its own.
    Exclusions(Vec<Exclusion>),
}

impl Says {
    fn len(&self) -> usize {
        match self {
            Self::Equations(equations) => equations.len(),
            Self::Exclusions(exclusions) => exclusions.len(),
        }
    }
}

/// A rule whose branches a `Split` asks: a `match`, or a statement that
/// takes a value apart. Sealed.
pub trait SplitKind: crate::kernel::steps::waiting::sealed::Sealed + Sized {
    /// What the rule answers once each branch is checked.
    type Ends;

    /// The type a branch has, where the value taken apart is `at`.
    ///
    /// # Errors
    ///
    /// What reading the motive refuses.
    fn branch_type<'s>(
        &self,
        check: &mut Typing<'_, 's>,
        environment: Environment,
        at: Value,
    ) -> Rule<Value>;

    /// Once each branch is checked.
    ///
    /// # Errors
    ///
    /// What the rule refuses there.
    fn ends<'s>(split: Box<Split<Self>>, check: &mut Typing<'_, 's>) -> Rule<Self::Ends>;
}

/// A `match` whose motive is answered: the motive, the branch it is
/// written as, whether a class of a quotient owes a proof, and where the
/// holdings of its branches begin.
pub struct OfMatch {
    motive: Motive,
    motive_branch: Option<Branch>,
    owes: bool,
    held_before: usize,
}

/// A statement that takes a value apart: the constructor it takes, its
/// motive, at which each other branch and the rest of the sequence are
/// checked, and the motive written where the rule writes.
pub struct OfTake {
    constructor: ConstructorNumber,
    motive: Motive,
    motive_branch: Option<Branch>,
    /// Where what the other branches hold begins among the holdings of
    /// branches.
    held_before: usize,
}

/// What a step of the branches of a `match`, or of a statement that
/// takes a value apart, answers.
#[must_use]
pub enum SplitStep<K: SplitKind> {
    /// The type a branch states for one of its hypotheses, asked where
    /// nothing is counted.
    AsksHypothesis(InAttempt<AskingHypothesis<K>>),
    /// A branch, under the refinement of its constructor, in force while
    /// the driver walks it and ended by the next step.
    AsksBranch(InAttempt<AskingBranch<K>>),
    /// The comparison of the type of a branch is blocked.
    Waits(Box<Waiting<BranchWaits<K>>>),
    /// Each branch is checked.
    Ends(K::Ends),
}

/// The rule asks the type a branch states for a hypothesis.
#[must_use]
pub struct AskingHypothesis<K> {
    split: Box<Split<K>>,
    binding: Box<Binding>,
}

/// The rule asks a branch: the refinement of its constructor is in force
/// and its fields and hypotheses are bound.
#[must_use]
pub struct AskingBranch<K> {
    split: Box<Split<K>>,
    offered: Box<Offered>,
}

/// A branch offered: what it binds, the type it has, the node it is
/// written in and the binders opened there, and the scrutinee given back
/// to the default branch.
struct Offered {
    entering: Entering,
    expected: Expected,
    node: Option<Fresh>,
    opened: Option<Opened>,
    given_back: Option<Typed<luminus_terms::Inferable>>,
}

/// Where a branch waits: the step that asked it, and what was given.
pub struct BranchWaits<K> {
    asking: AskingBranch<K>,
    answered: BranchPart,
}

/// What a `match` answers once each branch is checked: what a class of
/// a quotient owes, or the `match` typed.
#[must_use]
pub enum MatchEnds {
    /// The branch of the class at a value, where the rule did not write
    /// it: the driver of a finished term.
    AsksBranchAt(InAttempt<AskingBranchAt>),
    /// The proof that the branch gives one value for related values.
    AsksRespects(InAttempt<AskingRespects>),
    Typed(Typed),
}

/// What a `match` on a class of a quotient owes, in work: the two values
/// and the proof that they are related, under which the proof is asked,
/// and for each value given, the type of the `match` at its class and
/// the branch at it.
struct Respecting {
    split: Box<Split<OfMatch>>,
    names: [Local; 3],
    inside: Environment,
    parameters: Vec<Value>,
    class: Mention,
    first: Option<Branch>,
    sides: Vec<Side>,
}

/// A value related to another under a class of a quotient: the type of
/// the `match` at its class, and the branch at it.
type Side = (Value, Value);

/// The rule asks the branch of the class at a value, in the environment
/// of the `match`.
#[must_use]
pub struct AskingBranchAt {
    respecting: Box<Respecting>,
    value: Value,
    type_: Value,
}

/// The rule asks the proof that the branch gives one value for related
/// values, under the two values and the proof that they are related: its
/// type is to be the `Equal` of `equation`, the branch at the first, cast
/// to the type of the `match` at the class of the second, and the branch
/// at the second. It stands where nothing is counted.
#[must_use]
pub struct AskingRespects {
    respecting: Box<Respecting>,
    equation: Equation,
    opened: Option<Opened>,
}

/// A statement that takes a value apart, its other branches checked: the
/// rest of its sequence is the branch of its constructor, whose fields
/// and hypotheses are names of the sequence (`Rest::bind`).
#[must_use]
pub struct Rest {
    split: Box<Split<OfTake>>,
}

/// What binding the rest of a sequence as the branch of a constructor
/// answers: a hypothesis it asks, or what it bound.
#[must_use]
pub enum RestStep {
    /// The type the statement states for a hypothesis of its
    /// constructor, asked where nothing is counted.
    AsksHypothesis(InAttempt<AskingRest>),
    /// The names bound, each field and then each hypothesis; the
    /// statement is written, and what was learned holds to the end of
    /// the sequence (`Check::take_ends`).
    Bound(Vec<Local>),
}

/// The rule asks a hypothesis of the constructor a statement takes.
#[must_use]
pub struct AskingRest {
    taking: Box<BindingRest>,
    inside: Environment,
}

/// The rest of a sequence being bound as the branch of a constructor:
/// the refinement in force before it, the names bound and to bind, the
/// equations left, and the names the driver gives them.
struct BindingRest {
    split: Box<Split<OfTake>>,
    /// The type expected of what follows the statement, where its motive
    /// reads its variable.
    follows: Option<Value>,
    before: Option<Refinement>,
    fields: usize,
    bound: Vec<Local>,
    equations: Vec<Equation>,
    names: Vec<Option<Name>>,
}

impl<'s> Typing<'_, 's> {
    /// Opens, in a writer, a binder for each field and each hypothesis of
    /// a branch, the type of each hypothesis written back first.
    fn open_branch<E: From<Refusal>>(
        &mut self,
        node: Fresh,
        fields: &[Local],
        hypotheses: &[Local],
    ) -> Result<Option<Opened>, E> {
        if Typing::<'_, 's>::existing(node).is_some() {
            return Ok(None);
        }
        let mut opened = Opened::default();
        // The names a hypothesis type mentions are written as the binders
        // opened here: whoever runs the rules has none of them in scope yet.
        let mut naming = Vec::with_capacity(fields.len() + hypotheses.len());
        for &local in fields {
            opened.variables.extend(self.bind_local(node, Some(local)));
            naming.push((
                local,
                self.writer.depth().innermost().expect("a binder is open"),
            ));
        }
        for &local in hypotheses {
            let type_ = self.machine.region()[local].type_();
            let written = self.write_back(type_, Value::sort(None), &naming);
            opened.hypotheses.push(written.map_err(E::from)?);
            opened.variables.extend(self.bind_local(node, Some(local)));
            naming.push((
                local,
                self.writer.depth().innermost().expect("a binder is open"),
            ));
        }
        Ok(Some(opened))
    }

    /// Writes a branch opened, over its body.
    fn close_branch(
        &mut self,
        opened: Option<Opened>,
        names: &[Option<Name>],
        body: &Typed,
    ) -> Option<Branch> {
        let opened = opened?;
        let body = self.here(body);
        let named: Vec<(Variable, Option<Name>)> = opened
            .variables
            .iter()
            .enumerate()
            .map(|(at, variable)| (*variable, names.get(at).copied().flatten()))
            .collect();
        Some(self.writer.write_branch(&named, &opened.hypotheses, body))
    }

    /// Tries a constructor of a split. Where it fits and has a branch,
    /// the variables its unification defined are in force, its fields
    /// and its hypotheses are bound, and a branch of the count is begun.
    /// Where it does not fit and has a branch, the branch is walked where
    /// code runs, with nothing refined, and never returns. `subject` is the type of
    /// the value taken apart, the value, and its subject in the count.
    fn enter_constructor(
        &mut self,
        former: RigidNode,
        (constructor, number): (Mention, ConstructorNumber),
        has_branch: bool,
        (scrutinee_type, scrutinee, taken): (Value, Value, Option<u32>),
        environment: Environment,
    ) -> Rule<Entry> {
        let arm = Arm::Constructor(number);
        let before = self.machine.region().refined();
        let fits = self.converting().fit::<Refusal>(
            former,
            constructor,
            scrutinee_type,
            scrutinee,
            environment,
        )?;
        let Some(Fitted {
            constructed,
            left,
            defined,
            typed,
        }) = fits
        else {
            if !has_branch {
                return Ok(Entry::Omitted);
            }
            // No value of the constructor is at this type: its branch is
            // no code and no path, and its hypotheses contradict.
            let constructed = self
                .converting()
                .constructed(former, constructor, environment)?;
            let mut equations = self
                .converting()
                .index_equations(former, constructed.type_)?;
            equations.push(Equation {
                left: scrutinee,
                right: constructed.value,
                left_type: scrutinee_type,
                right_type: constructed.type_,
            });
            // It is checked at the motive at its constructor, as a branch
            // that fits is: the scrutinee is its constructor in the
            // branch, whether or not a value reaches it. Where the
            // constructor is of another type than the scrutinee, the
            // motive is asked at the scrutinee itself.
            let typed = self
                .converting()
                .converts_as_it_stands(constructed.type_, scrutinee_type)?;
            self.count_kept_mut().unreached_branch_begins();
            let entering = Entering {
                arm,
                before,
                fields: constructed.fields.iter().map(|field| field.0).collect(),
                hypotheses: Vec::new(),
                inside: constructed.inside,
                at: if typed { constructed.value } else { scrutinee },
                dead: true,
            };
            return Ok(Entry::Branch(entering, equations));
        };
        if !has_branch {
            // A constructor that is never built (rule 5 of Rules) needs
            // no branch: no value of it reaches the `match`. Its answer
            // is read under the refinement of its fit, and one that
            // waits on an unknown waits with it. One that waits on a
            // variable of the scope is not shown never built and needs
            // its branch. One that read what the block in work gives
            // later is left out, and owed: asked again where the block
            // is whole, anything but `Never` there wants the branch.
            let built = self.answered(|check| {
                check
                    .converting()
                    .constructor_built(former, number, constructor)
            });
            self.converting().refine_to(before);
            return Ok(match built {
                luminus_rules_conversion::class::Answered::NotFinal(built) => {
                    built?;
                    self.counting().oblige(Obligation::Unbuilt {
                        former,
                        number,
                        constructor,
                    })?;
                    Entry::Omitted
                }
                luminus_rules_conversion::class::Answered::Final(built) => match built? {
                    Built::Never => Entry::Omitted,
                    Built::Waits | Built::Yes => Entry::Missing,
                },
            });
        }
        // No value reaches the branch of a constructor that is never
        // built (rule 5 of Rules): it never returns.
        let never = matches!(
            self.converting()
                .constructor_built(former, number, constructor),
            Ok(Built::Never)
        );
        if never {
            self.count_kept_mut().unreached_branch_begins();
        } else {
            self.count_kept_mut().branch_begins();
        }
        for (local, value) in defined {
            self.count_kept_mut().refined(local, value);
        }
        let mut fields = Vec::with_capacity(constructed.fields.len());
        self.count_kept_mut()
            .branch_fields_begin(constructed.fields.len());
        for (field, (variable, mark)) in constructed.fields.iter().enumerate() {
            self.counting()
                .bound_out_of(*variable, *mark, (taken, field as u32), scrutinee);
            fields.push(*variable);
        }
        let entering = Entering {
            arm,
            before,
            fields,
            hypotheses: Vec::new(),
            inside: constructed.inside,
            at: if typed { constructed.value } else { scrutinee },
            dead: false,
        };
        Ok(Entry::Branch(entering, left))
    }

    /// Refuses unless a type is `function (fields, Equal(scrutinee,
    /// .C(fields))) -> Empty` of an exclusion: a function type of a binder
    /// for each field of the constructor, at the type of that field given
    /// the binders before it, then one of the known `Equal` of the
    /// scrutinee and the constructor at those binders, to the known
    /// `Empty`. Of a `type` with an index the `Equal` is of the tuples
    /// `(indices, scrutinee)` and `(its indices, .C(fields))`, at the
    /// tuple type of the indices and of the type at them, which the
    /// rules open as the equality of the indices and of the values cast
    /// along it (Cockx, Devriese and Piessens's telescopic equality).
    /// Levels aside: an equality is at every level.
    fn states_exclusion(&mut self, stated: Value, exclusion: &Exclusion) -> Result<(), Refusal> {
        if let Some(unknown) = self.converting().waits_on(stated)? {
            return Err(Refusal::Stuck(unknown));
        }
        let Some(closure) = self.converting().settled_head(stated)?.function_type() else {
            return Err(Wrong::HypothesisType.into());
        };
        let mut telescope = self.converting().telescope_of(closure)?;
        let mut fields = self.excluded_fields(exclusion)?;
        let count = fields
            .as_ref()
            .map_or(0, |fields| fields.count() - fields.given());
        if telescope.count() != count + 1 {
            return Err(Wrong::HypothesisType.into());
        }
        let mut answer = Conversion::Equal;
        let mut variables = Vec::with_capacity(count as usize);
        for _ in 0..count {
            let Some(fields) = &mut fields else {
                return Err(Wrong::HypothesisType.into());
            };
            let (stated, own) = (
                self.converting().parameter(&telescope)?,
                self.converting().parameter(fields)?,
            );
            let next = self.levels_aside(|check| check.converting().conversion(stated, own))?;
            answer = self.converting().and(answer, next);
            let variable = self.converting().bind(&mut telescope)?;
            self.converting().give(fields, variable)?;
            variables.push(Value::from(variable));
        }
        let equation = self.converting().parameter(&telescope)?;
        let Some(equality) = self.converting().equality(equation)? else {
            return Err(Wrong::HypothesisType.into());
        };
        let value = self.excluded_value(exclusion, &variables)?;
        let sides = match self.exclusion_indices(exclusion)? {
            None => [exclusion.scrutinee_type, exclusion.scrutinee, value],
            // Of a `type` with an index, the equality of the tuples of the
            // indices and the value, at the tuple type of the indices and
            // of the type at them: the constructor is of the type at its
            // own indices.
            Some((mut family, indices)) => {
                let Some(closure) = self.converting().settled_head(equality.of)?.tuple_type()
                else {
                    return Err(Wrong::HypothesisType.into());
                };
                let mut tuple = self.converting().telescope_of(closure)?;
                if tuple.count() != indices.len() as u32 + 1 {
                    return Err(Wrong::HypothesisType.into());
                }
                let mut bound = Vec::with_capacity(indices.len());
                for _ in 0..indices.len() {
                    let (stated, own) = (
                        self.converting().parameter(&tuple)?,
                        self.converting().parameter(&family)?,
                    );
                    let next =
                        self.levels_aside(|check| check.converting().conversion(stated, own))?;
                    answer = self.converting().and(answer, next);
                    let variable = self.converting().bind(&mut tuple)?;
                    self.converting().give(&mut family, variable)?;
                    bound.push(Value::from(variable));
                }
                let stated = self.converting().parameter(&tuple)?;
                let own = self.excluded_family(exclusion, &bound)?;
                let next = self.levels_aside(|check| check.converting().conversion(stated, own))?;
                answer = self.converting().and(answer, next);
                let mut left = indices;
                left.push(exclusion.scrutinee);
                let mut right = self.excluded_indices(exclusion, &variables)?;
                right.push(value);
                let left = self.converting().values(&left);
                let right = self.converting().values(&right);
                let (left, right) = (
                    self.machine.values().tuple(left),
                    self.machine.values().tuple(right),
                );
                [equality.of, left, right]
            }
        };
        for (stated, of) in [
            (equality.of, sides[0]),
            (equality.left, sides[1]),
            (equality.right, sides[2]),
        ] {
            let next = self.levels_aside(|check| check.converting().conversion(stated, of))?;
            answer = self.converting().and(answer, next);
        }
        self.converting().bind(&mut telescope)?;
        let result = self.converting().result(&telescope)?;
        let empty = match self
            .converting()
            .settled_head(result)?
            .member_applied(self.machine.region())
        {
            Some(rigid) => {
                rigid.arguments().is_none()
                    && self
                        .converting()
                        .is_known(rigid.global(), |known| known == Known::Empty)
            }
            None => false,
        };
        match answer {
            Conversion::Equal if empty => Ok(()),
            Conversion::Blocked(blocked) => Err(self.converting().refusal_of(blocked)),
            Conversion::Equal | Conversion::Apart(_) => Err(Wrong::HypothesisType.into()),
        }
    }

    /// The fields of the constructor of an exclusion, at the parameters
    /// of the type of the scrutinee; none where it has none.
    ///
    /// # Errors
    ///
    /// What reading the constructor refuses.
    pub fn excluded_fields(&mut self, exclusion: &Exclusion) -> Result<Option<Telescope>, Wrong> {
        Ok(self
            .converting()
            .fields_of(exclusion.former, exclusion.constructor)?
            .0)
    }

    /// The constructor of an exclusion at the parameters of the type of
    /// the scrutinee and at values for its fields.
    ///
    /// # Errors
    ///
    /// `Malformed` where a parameter has no value.
    pub fn excluded_value(
        &mut self,
        exclusion: &Exclusion,
        fields: &[Value],
    ) -> Result<Value, Wrong> {
        let [mut arguments, _] = self.exclusion_arguments(exclusion)?;
        arguments.extend_from_slice(fields);
        let arguments = (!arguments.is_empty()).then(|| self.converting().values(&arguments));
        Ok(self.machine.member_at(
            self.writer,
            RigidNode::new(exclusion.constructor, arguments),
        )?)
    }

    /// The parameters of the type of the scrutinee of an exclusion, and
    /// its indices.
    fn exclusion_arguments(&mut self, exclusion: &Exclusion) -> Result<[Vec<Value>; 2], Wrong> {
        let parameters = self
            .machine
            .parameters(self.writer, exclusion.former.global())?;
        let given = exclusion.former.given();
        let mut arguments = Vec::with_capacity(given.count() as usize);
        for position in 0..given.count() {
            let argument = self.machine.region().argument(given, position);
            arguments.push(argument.ok_or(Wrong::malformed())?);
        }
        if arguments.len() < parameters as usize {
            return Err(Wrong::malformed());
        }
        let indices = arguments.split_off(parameters as usize);
        Ok([arguments, indices])
    }

    /// Of an exclusion of a `type` with an index: the binders of the
    /// indices of its former, its parameters given, and the indices of
    /// the type of the scrutinee. None where it has no index.
    ///
    /// # Errors
    ///
    /// `Malformed` where the former is no function type.
    pub fn exclusion_indices(&mut self, exclusion: &Exclusion) -> Rule<Option<IndexedExclusion>> {
        let [parameters, indices] = self.exclusion_arguments(exclusion)?;
        if indices.is_empty() {
            return Ok(None);
        }
        let former = exclusion.former;
        let declared = self.machine.declared_type(self.writer, former.mention())?;
        let Some(closure) = self.converting().settled_head(declared)?.function_type() else {
            return Err(Wrong::malformed().into());
        };
        let mut telescope = self.converting().telescope_of(closure)?;
        for parameter in parameters {
            self.converting()
                .give(&mut telescope, parameter)
                .map_err(|_| Wrong::malformed())?;
        }
        Ok(Some((telescope, indices)))
    }

    /// The type of the scrutinee of an exclusion at other indices.
    ///
    /// # Errors
    ///
    /// `Malformed` where a parameter has no value.
    pub fn excluded_family(
        &mut self,
        exclusion: &Exclusion,
        indices: &[Value],
    ) -> Result<Value, Wrong> {
        let [mut arguments, _] = self.exclusion_arguments(exclusion)?;
        arguments.extend_from_slice(indices);
        let arguments = (!arguments.is_empty()).then(|| self.converting().values(&arguments));
        Ok(self
            .machine
            .member_at(self.writer, exclusion.former.at(arguments))?)
    }

    /// The indices the constructor of an exclusion gives its value at
    /// values of its fields.
    ///
    /// # Errors
    ///
    /// `Malformed` where the result of the constructor is no value of
    /// its former.
    pub fn excluded_indices(
        &mut self,
        exclusion: &Exclusion,
        fields: &[Value],
    ) -> Rule<Vec<Value>> {
        let parameters = self
            .machine
            .parameters(self.writer, exclusion.former.global())?;
        let (telescope, declared) = self
            .converting()
            .fields_of(exclusion.former, exclusion.constructor)?;
        let result = match telescope {
            Some(mut telescope) => {
                for &field in fields {
                    self.converting()
                        .give(&mut telescope, field)
                        .map_err(|_| Wrong::malformed())?;
                }
                self.converting()
                    .result(&telescope)
                    .map_err(|_| Wrong::malformed())?
            }
            None => declared,
        };
        let Some(rigid) = self
            .converting()
            .settled_head(result)?
            .member_applied(self.machine.region())
        else {
            return Err(Wrong::malformed().into());
        };
        let given = rigid.given();
        (parameters..given.count())
            .map(|position| {
                self.machine
                    .region()
                    .argument(given, position)
                    .ok_or(Wrong::malformed().into())
            })
            .collect()
    }

    /// The equations a branch binds a hypothesis for, of those its
    /// unification left: those whose two sides have one type, as the
    /// types stand. The one answer to what a branch binds after its
    /// fields, which the rule asks where it checks the branch and the
    /// probe gives whoever writes one (`typing/search.rs`).
    // tidy(decides bound_equations): the answer, where it is defined
    pub(crate) fn bound_equations(
        &mut self,
        equations: &[Equation],
    ) -> Result<Vec<Equation>, Wrong> {
        let mut kept = Vec::with_capacity(equations.len());
        for equation in equations {
            let (left, right) = (equation.left_type, equation.right_type);
            if self.levels_aside(|check| check.converting().converts_as_it_stands(left, right))? {
                kept.push(*equation);
            }
        }
        Ok(kept)
    }

    /// Refuses unless a type is the known `Equal` at the type and the two
    /// sides of an equation, levels aside: an equality is at every level.
    fn states_equation(&mut self, stated: Value, equation: &Equation) -> Result<(), Refusal> {
        if let Some(unknown) = self.converting().waits_on(stated)? {
            return Err(Refusal::Stuck(unknown));
        }
        let Some(equality) = self.converting().equality(stated)? else {
            return Err(Wrong::HypothesisType.into());
        };
        let mut answer = Conversion::Equal;
        for (stated, of) in [
            (equality.of, equation.left_type),
            (equality.left, equation.left),
            (equality.right, equation.right),
        ] {
            let next = self.levels_aside(|check| check.converting().conversion(stated, of))?;
            answer = self.converting().and(answer, next);
        }
        match answer {
            Conversion::Equal => Ok(()),
            Conversion::Blocked(blocked) => Err(self.converting().refusal_of(blocked)),
            Conversion::Apart(_) => Err(Wrong::HypothesisType.into()),
        }
    }

    /// The `type` a value taken apart is of, and its constructors: a
    /// `type` that is no record, or a record a `match` of no branch
    /// looks at, which its one constructor answers (rule 5 of Rules).
    fn taken_apart<E: From<Refusal>>(
        &mut self,
        type_: Value,
        branches: bool,
    ) -> Result<(RigidNode, Vec<Mention>), E> {
        let Some(former) = self
            .converting()
            .settled_head(type_)
            .map_err(E::from)?
            .rigid()
        else {
            return Err(Refusal::from(Wrong::NotAnInductive).into());
        };
        let former = self.machine.region()[former];
        let Some((_, parameters, _)) = self
            .machine
            .declaration(self.writer, former.global())
            .and_then(Declaration::former)
        else {
            return Err(refusal(Wrong::NotAnInductive));
        };
        let constructors = self
            .machine
            .constructor_mentions(self.writer, former.mention());
        let given = former.given().count();
        // A record is read by its fields, and a `match` with no branch
        // looks at it only to say that its constructor is never built.
        // A class of a quotient is no record: a `match` alone reads its
        // value.
        let quotient = self
            .converting()
            .values_of(former.global())
            .by_constructors()
            .is_none();
        if branches && constructors.len() == 1 && given == parameters && !quotient {
            return Err(refusal(Wrong::RecordMatched));
        }
        Ok((former, constructors))
    }

    /// Whether the rule of a `match` on a value of `type_` reads the
    /// class of its motive before it asks a branch: a proof that gives
    /// data only to a proposition, and a class of a quotient, which owes
    /// a proof where it gives data (`motive_matters`). For a driver that
    /// would find the motive once the branches are walked. O(the class of
    /// the type).
    ///
    /// # Errors
    ///
    /// At the bound of the check, and the unknown the type waits on.
    pub fn reads_motive(&mut self, type_: Value) -> Result<bool, Refusal> {
        let Some(former) = self
            .converting()
            .settled_head(type_)?
            .member_applied(self.machine.region())
        else {
            return Ok(self.converting().is_proposition(type_)?);
        };
        Ok(self.motive_matters(former, type_)?.is_some())
    }

    /// Whether a `type` of the block in work needs a tag (`needs_tag`).
    ///
    /// # Errors
    ///
    /// What the unification of its indices refuses.
    pub fn own_needs_tag(&mut self, former: luminus_terms::Member) -> Result<bool, Refusal> {
        let root = self.machine.root();
        let global = self
            .machine
            .resolve(self.writer, root, luminus_terms::Target::Own(former));
        self.converting().needs_tag(global)
    }

    /// Whether a type is a `type` applied: one whose values have
    /// constructors to look at, and not a declared type.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a type no typed term has.
    pub fn has_constructors(&mut self, type_: Value) -> Rule<bool> {
        let Some(former) = self
            .converting()
            .settled_head(type_)?
            .member_applied(self.machine.region())
        else {
            return Ok(false);
        };
        Ok(self
            .machine
            .declaration(self.writer, former.global())
            .and_then(Declaration::former)
            .is_some())
    }

    /// How many constructors a proof by cases on a value of a type asks the
    /// probe of (`probe`): every constructor of a `type` that is no
    /// quotient, of which those that do not fit have no branch. None for
    /// any other type, and for a `type` of one constructor and no index,
    /// which a `match` does not take apart.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn constructors_split(&mut self, type_: Value) -> Rule<Option<usize>> {
        let Some(former) = self
            .converting()
            .settled_head(type_)?
            .member_applied(self.machine.region())
        else {
            return Ok(None);
        };
        let Some((_, parameters, _)) = self
            .machine
            .declaration(self.writer, former.global())
            .and_then(Declaration::former)
        else {
            return Ok(None);
        };
        if self
            .converting()
            .values_of(former.global())
            .by_constructors()
            .is_none()
        {
            return Ok(None);
        }
        let indexed = former.given().count() != parameters;
        let count = self
            .machine
            .constructors(self.writer, former.global())
            .len();
        Ok((count > 1 || (indexed && count == 1)).then_some(count))
    }

    /// The binders of the constructor of a number of a type, the
    /// parameters of the type given: its fields are those left. None for
    /// a constructor with no binder, and for a type that is no `type` or
    /// has no such constructor. A driver reads the names of the fields
    /// there.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a type no typed term has.
    pub fn fields_at(
        &mut self,
        type_: Value,
        number: ConstructorNumber,
    ) -> Rule<Option<Telescope>> {
        let Some(former) = self
            .converting()
            .settled_head(type_)?
            .member_applied(self.machine.region())
        else {
            return Ok(None);
        };
        let Some(_) = self
            .machine
            .declaration(self.writer, former.global())
            .and_then(Declaration::former)
        else {
            return Ok(None);
        };
        let Some(constructor) =
            self.machine
                .constructor_mention(self.writer, former.mention(), number)
        else {
            return Ok(None);
        };
        Ok(self.converting().fields_of(former, constructor)?.0)
    }

    /// Whether a value mentions a variable that a refinement in force,
    /// made under `since`, defined: what an unknown made under `since`
    /// may not be solved with, since a branch would teach the outside
    /// what only it knows (`language/syntax.md`, The motive).
    ///
    /// # Errors
    ///
    /// The unknown the value waits on, and the bound of the check.
    pub fn holds_refined(
        &mut self,
        value: Value,
        since: Option<Refinement>,
    ) -> Result<bool, Refusal> {
        let refined = self.machine.region().refined_under(since);
        if refined.is_empty() {
            return Ok(false);
        }
        let mut sought = |met: Met| matches!(met, Met::Local(local) if refined.contains(&local));
        let mut walk = Walk::new(&mut sought);
        match self.converting().mentions(&mut walk, value, false)? {
            Mentions::No => Ok(false),
            Mentions::Waits(unknown) => Err(Refusal::Stuck(unknown)),
            Mentions::Somewhere | Mentions::UnderConstructors => Ok(true),
        }
    }

    /// Whether a reading that began at `start` read the value a
    /// refinement in force, made under `since`, defined for a variable
    /// the scope of `unknown` sees: what the reading found, as a weak head
    /// read through that variable, holds only where the refinement is in
    /// force, and the variable is a second solution there, so an unknown
    /// made under `since` is not solved with it, as with a value that
    /// names the variable (`holds_refined`). A variable the unknown's
    /// scope does not see, made since, gives no other solution. O(the
    /// refinements read and those in force).
    pub fn read_through_refined(
        &mut self,
        start: crate::value::ReadingStart,
        since: Option<Refinement>,
        unknown: luminus_terms::Unknown,
    ) -> bool {
        let refined = self.machine.region().refined_under(since);
        if refined.is_empty() {
            return false;
        }
        let read = self.machine.region().read_variables(start);
        read.into_iter().any(|local| {
            refined.contains(&local) && self.local_level(local, Some(unknown)).is_some()
        })
    }

    /// The end of the sequence of a statement that took a value apart:
    /// its branch ends, and what its unification defined is in force no
    /// more. The answer is what its other branches hold that may not
    /// end, which is the sequence's, as what the branches of a `match`
    /// hold is the `match`'s: they give the value of the sequence.
    pub(crate) fn take_ends(
        &mut self,
        taking: Taking,
    ) -> Option<Box<crate::kernel::termination::holds::Holding>> {
        self.converting().refine_to(taking.before);
        self.count_kept_mut().branch_ends();
        self.count_kept_mut().branches_end();
        let held = self.kept.held_mut().branches_end(taking.held_before);
        crate::kernel::termination::holds::Holding::joined(held)
    }
}

/// The constructors a rule asks in turn: those with a branch of their
/// own where there is a default branch, every one otherwise.
fn asked_in_turn(own: &[ConstructorNumber], default: bool, count: usize) -> Vec<ConstructorNumber> {
    if default {
        own.to_vec()
    } else {
        ConstructorNumber::each(count).collect()
    }
}

/// Refuses unless the constructors with a branch of their own are in
/// order and of the type, and the one a statement takes, `but`, is of
/// the type and has none.
fn branches_stand(
    own: &[ConstructorNumber],
    but: Option<ConstructorNumber>,
    count: usize,
) -> Result<(), Wrong> {
    let last = ConstructorNumber::each(count).next_back();
    let out = |number: ConstructorNumber| last.is_none_or(|last| number > last);
    if !own.is_sorted_by(|one, other| one < other)
        || own.last().is_some_and(|last| out(*last))
        || but.is_some_and(|but| out(but) || own.binary_search(&but).is_ok())
    {
        return Err(Wrong::BranchCount);
    }
    Ok(())
}

impl<'s> Typing<'_, 's> {
    /// The rule of a `match`. The type of the scrutinee is a `type` that
    /// is no record. `own` holds the numbers of the constructors that
    /// have a branch, in order, and `default` says there is a branch for
    /// the others. The motive is a type under a variable of the type of
    /// the scrutinee, and the `match` has the motive at the scrutinee.
    /// The first step asks the motive (`AskingMotive`); then each
    /// hypothesis a branch binds and each branch (`SplitStep`); then, on
    /// a class of a quotient whose type is no proposition, what it owes
    /// (`MatchEnds`).
    ///
    /// The scrutinee is what the driver walked as `subject`. A `match` on
    /// a value in the program is one use of it; one that runs looks at a
    /// value out of the program only where at most one constructor fits
    /// (rule 5 of Rules). Each field a branch binds is held as the
    /// scrutinee holds it, and the branches agree on what they use of the
    /// values used once. A `match` with no branch never returns.
    ///
    /// # Errors
    ///
    /// `NotAnInductive`, `RecordMatched`, `BranchCount`, and the unknown
    /// the type of the scrutinee waits on.
    pub fn eliminate(
        &mut self,
        node: Fresh,
        scrutinee: Typed<luminus_terms::Inferable>,
        subject: &Subject,
        own: Vec<ConstructorNumber>,
        default: bool,
    ) -> Rule<InAttempt<AskingMotive>> {
        let environment = self.writer.environment(node);
        self.take(&scrutinee)?;
        let scrutinee_term = self.here(&scrutinee);
        let arms = (own, default, None);
        let (mut split, under) =
            self.split_of(Some(node), environment, &scrutinee, scrutinee_term, arms)?;
        self.counting().names_its_value(subject)?;
        split.taken = self.count_kept_mut().take_subject(subject, split.subject());
        // The motive, under one binder of the type of the scrutinee.
        let motive_variable = self.bind_local(node, Some(under.variable));
        self.writer.stand_in(node, under.inside);
        self.count_kept_mut().enter_type();
        let asking = AskingMotive {
            split: Box::new(split),
            inside: under.inside,
            variable: under.variable,
            motive_variable,
        };
        Ok(InAttempt::made(&*self.work, asking))
    }

    /// What a `match` and a statement that takes a value apart ask of the
    /// value alike, written once, so the two cannot differ in it: the
    /// `type` it is of and its constructors, whether it is the value in a
    /// cell read for its tag, that the constructors named are of the type
    /// and in order, and the variable the motive is read under, in an
    /// environment of its own. `scrutinee` is taken already, and
    /// `scrutinee_term` is its term where the rule stands. `but` is the
    /// constructor a statement takes the value apart by.
    ///
    /// # Errors
    ///
    /// `NotAnInductive`, `RecordMatched`, `BranchCount`, and the unknown
    /// the type of the scrutinee waits on.
    fn split_of(
        &mut self,
        node: Option<Fresh>,
        environment: Environment,
        scrutinee: &Typed<luminus_terms::Inferable>,
        scrutinee_term: luminus_terms::Inferable,
        (own, default, but): (Vec<ConstructorNumber>, bool, Option<ConstructorNumber>),
    ) -> Rule<(Split<()>, UnderMotive)> {
        let scrutinee_type = scrutinee.type_();
        let in_cell = InCell::of(self.writer.form(scrutinee_term.term()));
        let scrutinee = self.value(scrutinee)?;
        let branches = !own.is_empty() || default || but.is_some();
        let (former, constructors) = self.taken_apart::<Refusal>(scrutinee_type, branches)?;
        branches_stand(&own, but, constructors.len())?;
        let variable = self.machine.values().local(scrutinee_type);
        let frame = self.machine.values().frame(environment, 1);
        self.machine.values().give_in_frame(frame, 0, variable);
        let inside = Environment::of(environment, frame, 1);
        let numbers = asked_in_turn(&own, default, constructors.len());
        let split = Split {
            node,
            environment,
            scrutinee_type,
            scrutinee,
            scrutinee_term,
            in_cell,
            taken: None,
            former,
            constructors,
            own,
            default,
            but,
            numbers,
            next: 0,
            written: Vec::new(),
            otherwise: None,
            // The constructor a statement takes fits.
            fitting: usize::from(but.is_some()),
            kind: (),
        };
        Ok((split, UnderMotive { inside, variable }))
    }

    /// The rule of a statement that takes a value apart by the
    /// constructor of a number: each field is a name of the sequence from
    /// the next statement on, then each hypothesis, and what the
    /// unification defines stays in force to the end of the sequence.
    /// `own` and `default` say which other constructors have a branch, as
    /// for a `match`; such a branch gives the value of the sequence, of
    /// the motive at its constructor. The first step asks the motive,
    /// where nothing runs, as a `match` asks its own: at the value it is
    /// to fit the type expected of the sequence where the statement
    /// stands, and it is what a sequence that stops at the statement is
    /// written back at (`quote.rs`). Then each other branch (`SplitStep`),
    /// then the rest of the sequence (`Rest`), of the motive at the
    /// constructor taken, which the driver gives back at its end
    /// (`take_ends`), the last taken first.
    ///
    /// # Errors
    ///
    /// `SequenceUnexpected` where no type is expected of the sequence,
    /// `NotAnInductive`, `RecordMatched`, `BranchCount`, and the unknown
    /// the type of the value waits on.
    pub fn take_statement(
        &mut self,
        sequence: &crate::kernel::scope::Sequence,
        value: Typed<luminus_terms::Inferable>,
        subject: Subject,
        constructor: ConstructorNumber,
        own: Vec<ConstructorNumber>,
        default: bool,
    ) -> Rule<InAttempt<AskingStated>> {
        // The other branches give the value of the sequence, which has a
        // type only where one is expected.
        let expected = sequence.expected().ok_or(Wrong::SequenceUnexpected)?;
        self.take(&value)?;
        let at = sequence.next_at();
        let value_term = self.statement_part(at, 0, &value)?;
        // The other branches stand where the statement does.
        let node = sequence.writes().then_some(Fresh::NEW);
        let arms = (own, default, Some(constructor));
        let (split, under) = self.split_of(node, sequence.inside(), &value, value_term, arms)?;
        // The motive, under one binder of the type of the value.
        let motive_variable = node.and_then(|node| {
            let variable = self.bind_local(node, Some(under.variable));
            self.writer.stand_in(node, under.inside);
            variable
        });
        self.count_kept_mut().enter_type();
        let asking = AskingStated {
            split: split.with_kind(Stating {
                constructor,
                expected,
                at,
                subject,
            }),
            inside: under.inside,
            variable: under.variable,
            motive_variable,
        };
        Ok(InAttempt::made(&*self.work, asking))
    }

    /// The hypotheses of a default branch: for each constructor that has
    /// a branch of its own, and the one a statement takes, that the
    /// scrutinee is no value of it (`Stated::Excluded`); none where the
    /// type of the scrutinee lacks a parameter.
    fn exclusions(
        &mut self,
        former: RigidNode,
        constructors: &[Mention],
        numbers: &[ConstructorNumber],
        (scrutinee, scrutinee_type): (Value, Value),
    ) -> Result<Vec<Exclusion>, Wrong> {
        let parameters = self.machine.parameters(self.writer, former.global())?;
        if numbers.is_empty() || former.given().count() < parameters {
            return Ok(Vec::new());
        }
        numbers
            .iter()
            .map(|&number| {
                Ok(Exclusion {
                    former,
                    constructor: *number.item(constructors).ok_or(Wrong::BranchCount)?,
                    scrutinee,
                    scrutinee_type,
                })
            })
            .collect()
    }

    /// A hypothesis a branch binds, of the type it states, once the rule
    /// checked it: an erased variable.
    /// A motive that reads nothing of its variable, the type expected,
    /// written where the writer stands, under the motive's binder, which
    /// whoever runs the rules has not in scope: its variable is named
    /// there.
    fn constant_motive_written(
        &mut self,
        expected: Expected,
        variable: Local,
    ) -> Result<Term, Refusal> {
        let naming: Vec<_> = self.machine.region()[variable]
            .level()
            .map(|level| (variable, level))
            .into_iter()
            .collect();
        self.write_back(expected.type_(), Value::sort(None), &naming)
    }

    fn hypothesis_bound(&mut self, stated: Value) -> Local {
        let variable = self.machine.values().local(stated);
        self.counting().bound(variable, Some(Class::Ghost), None, 0);
        variable
    }
}

impl AskingMotive {
    /// The environment the motive is under: that of the `match`, and the
    /// variable.
    #[must_use]
    pub fn inside(&self) -> Environment {
        self.inside
    }
}

impl<'s> InAttempt<AskingMotive> {
    /// The motive: the type expected of the `match`, whatever the
    /// scrutinee, or a family typed under the variable.
    ///
    /// # Errors
    ///
    /// `Misplaced`, `NotAType`, what is read of the motive, and what the
    /// first branch refuses.
    pub fn answer(self, check: &mut Typing<'_, 's>, motive: Motive) -> Rule<SplitStep<OfMatch>> {
        let AskingMotive {
            split,
            variable,
            motive_variable,
            ..
        } = self.taken(&*check.work)?;
        let node = split.node.ok_or(Wrong::malformed())?;
        match &motive {
            Motive::Family(family) => check.take(family)?,
            Motive::Constant(expected) => _ = check.asked_at(*expected)?,
        }
        check.count_kept_mut().leave();
        check.writer.stand_in(node, split.environment);
        let motive_term = match &motive {
            Motive::Constant(expected) => match motive_variable {
                Some(_) => Some(check.constant_motive_written(*expected, variable)?),
                None => None,
            },
            Motive::Family(family) => {
                check.is_sort(family.type_())?;
                Some(check.here(family))
            }
        };
        let motive_branch = match (motive_variable, motive_term) {
            (Some(variable), Some(body)) => {
                Some(check.writer.write_branch(&[(variable, None)], &[], body))
            }
            _ => None,
        };
        let kind = OfMatch {
            motive,
            motive_branch,
            owes: false,
            held_before: 0,
        };
        // What may be read out of a proof, and of a class of a quotient.
        let at_variable = kind.branch_type(check, split.environment, variable.into())?;
        let owes = check.match_reads(split.former, split.scrutinee_type, at_variable)?;
        check.count_kept_mut().branches_begin();
        // What the branches hold that may not end is the value's.
        let kind = OfMatch {
            owes,
            held_before: check.kept.held().branches_held(),
            ..kind
        };
        (*split).with_kind(kind).next_branch(check)
    }
}

impl AskingStated {
    /// The environment the motive is under: before the statement, and
    /// the variable of the motive.
    #[must_use]
    pub fn inside(&self) -> Environment {
        self.inside
    }

    /// The type expected of the sequence where the statement stands.
    #[must_use]
    pub fn expected(&self) -> Expected {
        self.split.kind.expected
    }
}

impl<'s> InAttempt<AskingStated> {
    /// The motive the statement states, as a `match` answers its own: at
    /// the value it takes apart, it is to fit the type expected of the
    /// sequence where the statement stands. A motive no rule checked so
    /// would give what follows any type.
    ///
    /// # Errors
    ///
    /// `Misplaced`, `NotAType`, `Mismatch`, and what comes after.
    pub fn answer(self, check: &mut Typing<'_, 's>, motive: Motive) -> Rule<Next<StatedWaits>> {
        let AskingStated {
            split,
            variable,
            motive_variable,
            ..
        } = self.taken(&*check.work)?;
        match &motive {
            Motive::Family(family) => check.take(family)?,
            Motive::Constant(expected) => _ = check.asked_at(*expected)?,
        }
        check.count_kept_mut().leave();
        if let Motive::Family(family) = &motive {
            check.is_sort(family.type_())?;
        }
        let written = match motive_variable {
            Some(motive_variable) => {
                let body = match &motive {
                    Motive::Family(family) => check.statement_part(split.kind.at, 1, family)?,
                    Motive::Constant(expected) => {
                        let written = check.constant_motive_written(*expected, variable)?;
                        check.statement_written_under(
                            split.kind.at,
                            1,
                            written,
                            Value::sort(None),
                        )?
                    }
                };
                Some(
                    check
                        .writer
                        .write_branch(&[(motive_variable, None)], &[], body),
                )
            }
            None => None,
        };
        if let Some(node) = split.node {
            check.writer.stand_in(node, split.environment);
        }
        let at_value = motive.at(check, split.environment, split.scrutinee)?;
        let motive = StatedMotive {
            motive,
            written,
            variable,
        };
        match check.fit_or_waits(split.kind.expected.type_(), at_value)? {
            Compared::Holds => Ok(Next::Step((*split).stated_holds(check, motive)?)),
            Compared::Waits(blocked, comparison) => Ok(Next::Waits(Box::new(Waiting::new(
                StatedWaits { split, motive },
                blocked,
                comparison,
            )))),
        }
    }
}

impl<'s> Split<Stating> {
    /// The motive at the value fits the type expected: the statement
    /// takes its value apart, and its other branches are asked.
    fn stated_holds(
        self,
        check: &mut Typing<'_, 's>,
        motive: StatedMotive,
    ) -> Rule<SplitStep<OfTake>> {
        // The rest of a block is no branch that could show it gives one
        // value for related values: a class is read by a `match`.
        let at_variable = motive
            .motive
            .at(check, self.environment, motive.variable.into())?;
        if check.match_reads(self.former, self.scrutinee_type, at_variable)? {
            return Err(
                Wrong::Fault(luminus_rules_block_in_work::run::FaultKind::QuotientRead).into(),
            );
        }
        check.counting().names_its_value(&self.kind.subject)?;
        let taken = check
            .count_kept_mut()
            .take_subject(&self.kind.subject, self.subject());
        check.count_kept_mut().branches_begin();
        let kind = OfTake {
            constructor: self.kind.constructor,
            motive: motive.motive,
            motive_branch: motive.written,
            held_before: check.kept.held().branches_held(),
        };
        let mut split = self.with_kind(kind);
        split.taken = taken;
        split.next_branch(check)
    }
}

impl GoesOn for StatedWaits {
    type Step = SplitStep<OfTake>;

    fn go_on<'s>(self, check: &mut Typing<'_, 's>) -> Rule<Self::Step> {
        (*self.split).stated_holds(check, self.motive)
    }
}

impl crate::kernel::steps::waiting::sealed::Sealed for StatedWaits {}

/// The variable the motive of a case is read under, and the environment
/// that holds it (`Typing::split_of`).
struct UnderMotive {
    inside: Environment,
    variable: Local,
}

impl<K> Split<K> {
    /// The scrutinee as the count takes it, a subject taken apart: the
    /// one maker of it, for a `match` and for a statement.
    fn subject(&self) -> SubjectKind {
        SubjectKind::Taken {
            type_: self.scrutinee_type,
            constructors: self.constructors.len() as u32,
            environment: Some(self.environment),
            in_cell: self.in_cell,
        }
    }

    /// The same split, for the rule as it stands now.
    fn with_kind<L>(self, kind: L) -> Box<Split<L>> {
        let Split {
            node,
            environment,
            scrutinee_type,
            scrutinee,
            scrutinee_term,
            in_cell,
            taken,
            former,
            constructors,
            own,
            default,
            but,
            numbers,
            next,
            written,
            otherwise,
            fitting,
            kind: _,
        } = self;
        Box::new(Split {
            node,
            environment,
            scrutinee_type,
            scrutinee,
            scrutinee_term,
            in_cell,
            taken,
            former,
            constructors,
            own,
            default,
            but,
            numbers,
            next,
            written,
            otherwise,
            fitting,
            kind,
        })
    }
}

impl<'s, K: SplitKind> Split<K> {
    /// The next branch: of the next constructor that fits and has one,
    /// then the default branch; once each is checked, what the rule ends
    /// with.
    fn next_branch(mut self: Box<Self>, check: &mut Typing<'_, 's>) -> Rule<SplitStep<K>> {
        while let Some(&number) = self.numbers.get(self.next) {
            self.next += 1;
            if Some(number) == self.but {
                continue;
            }
            let has_branch = self.own.binary_search(&number).is_ok();
            let constructor = *number.item(&self.constructors).ok_or(Wrong::BranchCount)?;
            let subject = (self.scrutinee_type, self.scrutinee, self.taken);
            let entry = check.enter_constructor(
                self.former,
                (constructor, number),
                has_branch,
                subject,
                self.environment,
            )?;
            match entry {
                Entry::Omitted => {}
                Entry::Missing => return Err(Wrong::MissingBranch(number).into()),
                Entry::Branch(entering, equations) => {
                    self.fitting += usize::from(!entering.dead);
                    return self.hypotheses(check, entering, Says::Equations(equations));
                }
            }
        }
        if self.default && self.next == self.numbers.len() {
            self.next += 1;
            return self.default_branch(check);
        }
        K::ends(self, check).map(SplitStep::Ends)
    }

    /// The branch of every constructor that has none of its own. It binds
    /// nothing and refines nothing, and it does not take the value
    /// apart: the use the rule made of the scrutinee is the branch's to
    /// make (`default_begins`). Which of those constructors fit is not
    /// asked here: each counts as one that does, and the replay asks each
    /// where rule 5 needs the number (`fitting`). With none left the
    /// branch is no code. Its hypotheses exclude the constructors with a
    /// branch of their own and the one a statement takes.
    fn default_branch(mut self: Box<Self>, check: &mut Typing<'_, 's>) -> Rule<SplitStep<K>> {
        let mut excluded = self.own.clone();
        if let Some(but) = self.but {
            let at = excluded.partition_point(|&number| number < but);
            excluded.insert(at, but);
        }
        let others = self.constructors.len().saturating_sub(excluded.len());
        if others > 0 {
            check.count_kept_mut().branch_begins();
            check.count_kept_mut().default_begins(self.taken);
        } else {
            check.count_kept_mut().unreached_branch_begins();
        }
        self.fitting += others;
        let sides = (self.scrutinee, self.scrutinee_type);
        let exclusions = check.exclusions(self.former, &self.constructors, &excluded, sides)?;
        let entering = Entering {
            arm: Arm::Default,
            before: check.converting().refinement(),
            fields: Vec::new(),
            hypotheses: Vec::new(),
            inside: self.environment,
            at: self.scrutinee,
            dead: others == 0,
        };
        self.hypotheses(check, entering, Says::Exclusions(exclusions))
    }

    /// The hypotheses of a branch entered, each asked in turn, in a frame
    /// of the fields and the hypotheses; none, and the branch asked, where
    /// it binds none. An equation whose two sides have two types is no
    /// hypothesis.
    // tidy(decides bound_equations): the rule, at a branch of a `match`
    fn hypotheses(
        self: Box<Self>,
        check: &mut Typing<'_, 's>,
        entering: Entering,
        says: Says,
    ) -> Rule<SplitStep<K>> {
        let says = match says {
            Says::Equations(equations) => Says::Equations(check.bound_equations(&equations)?),
            exclusions @ Says::Exclusions(_) => exclusions,
        };
        if says.len() == 0 {
            return self.offers(check, entering);
        }
        let offset = entering.fields.len() as u32;
        let frame = check
            .machine
            .values()
            .frame(self.environment, offset as usize + says.len());
        for (field, variable) in entering.fields.iter().enumerate() {
            check
                .machine
                .values()
                .give_in_frame(frame, field as u32, *variable);
        }
        let binding = Binding {
            entering,
            says,
            frame,
            offset,
        };
        self.asks_hypothesis(check, Box::new(binding))
    }

    fn asks_hypothesis(
        self: Box<Self>,
        check: &mut Typing<'_, 's>,
        binding: Box<Binding>,
    ) -> Rule<SplitStep<K>> {
        check.count_kept_mut().enter_type();
        let asking = AskingHypothesis {
            split: self,
            binding,
        };
        Ok(SplitStep::AsksHypothesis(InAttempt::made(
            &*check.work,
            asking,
        )))
    }

    /// Asks a branch, its fields and its hypotheses bound: a rule that
    /// writes opens a binder for each and writes the branch the driver
    /// answers, which stands in the environment of the branch. The
    /// default branch of a statement is written where the statement
    /// stands, as a `match`'s.
    fn offers(
        self: Box<Self>,
        check: &mut Typing<'_, 's>,
        entering: Entering,
    ) -> Rule<SplitStep<K>> {
        let expected = self
            .kind
            .branch_type(check, self.environment, entering.at)?;
        let expected = check.expected(expected);
        let default = entering.arm == Arm::Default;
        let given_back = default
            .then(|| check.given_back(self.scrutinee_term, self.scrutinee_type, self.environment));
        let node = match self.node {
            Some(node) => Some(node),
            None if default => Some(<Typing<'_, 's>>::read_node(
                self.scrutinee_term.term(),
                self.environment,
            )),
            None => None,
        };
        let opened = match node {
            Some(node) => {
                let opened =
                    check.open_branch::<Refusal>(node, &entering.fields, &entering.hypotheses)?;
                check.writer.stand_in(node, entering.inside);
                opened
            }
            None => None,
        };
        let offered = Offered {
            entering,
            expected,
            node,
            opened,
            given_back,
        };
        let asking = AskingBranch {
            split: self,
            offered: Box::new(offered),
        };
        Ok(SplitStep::AsksBranch(InAttempt::made(&*check.work, asking)))
    }
}

impl<K: SplitKind> AskingHypothesis<K> {
    /// The hypothesis asked.
    #[must_use]
    pub fn hypothesis(&self) -> Hypothesis<'_> {
        let position = self.binding.entering.hypotheses.len();
        let stated = match &self.binding.says {
            Says::Equations(equations) => Stated::Equation(&equations[position]),
            Says::Exclusions(exclusions) => Stated::Excluded(exclusions[position]),
        };
        let inside = Environment::of(
            self.split.environment,
            self.binding.frame,
            self.binding.offset + position as u32,
        );
        Hypothesis {
            arm: self.binding.entering.arm,
            position,
            stated,
            inside,
        }
    }
}

impl<'s, K: SplitKind> InAttempt<AskingHypothesis<K>> {
    /// The type the branch states for the hypothesis, none where it
    /// states none: the known `Equal` of its equation, or that the
    /// scrutinee is no value of the constructor it excludes. A default
    /// branch, and a branch for a constructor that does not fit, states
    /// all of them or none.
    ///
    /// # Errors
    ///
    /// `FieldCount` where the branch states none, `HypothesisType` where
    /// it states another, and what comes after.
    pub fn answer(self, check: &mut Typing<'_, 's>, stated: Option<Value>) -> Rule<SplitStep<K>> {
        let AskingHypothesis { split, mut binding } = self.taken(&*check.work)?;
        check.count_kept_mut().leave();
        let position = binding.entering.hypotheses.len();
        let stated = match (&binding.says, stated) {
            // A branch for a constructor that does not fit, which states
            // none of the equations it began with, binds none: a branch
            // checked where its scrutinee was a variable stated none, and
            // it is typed so under any refinement of the variable.
            (Says::Equations(_), None) if binding.entering.dead && position == 0 => {
                let mut entering = binding.entering;
                entering.inside = split.environment;
                return split.offers(check, entering);
            }
            (Says::Equations(equations), stated) => {
                let stated = stated.ok_or(Wrong::FieldCount)?;
                let equation = equations.get(position).ok_or(Wrong::malformed())?;
                check.states_equation(stated, equation)?;
                stated
            }
            (Says::Exclusions(exclusions), Some(stated)) => {
                let exclusion = exclusions.get(position).ok_or(Wrong::malformed())?;
                check.states_exclusion(stated, exclusion)?;
                stated
            }
            // None where nothing could state them, as a block with no
            // `Equal`.
            (Says::Exclusions(_), None) if position == 0 => {
                let mut entering = binding.entering;
                entering.inside = split.environment;
                return split.offers(check, entering);
            }
            (Says::Exclusions(_), None) => return Err(Wrong::FieldCount.into()),
        };
        let variable = check.hypothesis_bound(stated);
        let at = binding.offset + position as u32;
        check
            .machine
            .values()
            .give_in_frame(binding.frame, at, variable);
        binding.entering.hypotheses.push(variable);
        if binding.entering.hypotheses.len() < binding.says.len() {
            return split.asks_hypothesis(check, binding);
        }
        let mut entering = binding.entering;
        entering.inside = Environment::of(split.environment, binding.frame, at + 1);
        split.offers(check, entering)
    }
}

impl<'s, K: SplitKind> InAttempt<AskingBranch<K>> {
    /// The branch asked: the driver walks it under the refinement of its
    /// constructor, in force until the next step. The scrutinee given
    /// back to the default branch is in the first offer alone.
    ///
    /// # Errors
    ///
    /// `Misplaced` where the attempt the step was made in was given up:
    /// the environment and the fields offered name values of that
    /// attempt, which no longer are.
    pub fn offer<'a>(&'a mut self, check: &Typing<'_, 's>) -> Result<Offer<'a>, Wrong> {
        let offered = &mut *self.open(&*check.work)?.offered;
        Ok(Offer {
            arm: offered.entering.arm,
            inside: offered.entering.inside,
            fields: &offered.entering.fields,
            hypotheses: &offered.entering.hypotheses,
            expected: offered.expected,
            dead: offered.entering.dead,
            given_back: offered.given_back.take(),
        })
    }

    /// The branch: the names of its fields, and its body, of the type the
    /// branch has. The refinement of the branch ends here.
    ///
    /// # Errors
    ///
    /// `Misplaced`, `Mismatch`, and what comes after.
    pub fn answer(self, check: &mut Typing<'_, 's>, answered: BranchPart) -> Rule<SplitStep<K>> {
        let asking = self.taken(&*check.work)?;
        let found = answered.body.type_();
        let expected = check.asked_at(asking.offered.expected)?;
        if found != expected {
            let compared = check.has_type_or_waits(found, expected, |check| {
                check.value(&answered.body).map_err(Refusal::from)
            })?;
            if let Compared::Waits(blocked, comparison) = compared {
                let waits = BranchWaits { asking, answered };
                return Ok(SplitStep::Waits(Box::new(Waiting::new(
                    waits, blocked, comparison,
                ))));
            }
        }
        asking.taken(check, answered)
    }
}

impl<'s, K: SplitKind> AskingBranch<K> {
    /// The branch, once its type is the one it has: taken, written, and
    /// its refinement ended.
    fn taken(self, check: &mut Typing<'_, 's>, mut answered: BranchPart) -> Rule<SplitStep<K>> {
        let Self { mut split, offered } = self;
        let Offered {
            entering,
            expected,
            node,
            opened,
            ..
        } = *offered;
        // What the branch holds that may not end is the value's, the
        // rule's whatever its run writes.
        let held = answered.body.holding_taken();
        check.take(&answered.body)?;
        check.kept.held_mut().branch_holds(held.map(|held| *held));
        check.counting().value_ends_path(expected.type_());
        let written = match node {
            Some(node) => {
                check.writer.stand_in(node, split.environment);
                check.close_branch(opened, &answered.names, &answered.body)
            }
            None => None,
        };
        check.converting().refine_to(entering.before);
        check.count_kept_mut().branch_ends();
        match (entering.arm, written) {
            (Arm::Constructor(number), Some(branch)) => split.written.push((number, branch)),
            (Arm::Default, written) => split.otherwise = written,
            _ => {}
        }
        split.next_branch(check)
    }
}

impl<K: SplitKind> GoesOn for BranchWaits<K> {
    type Step = SplitStep<K>;

    fn go_on<'s>(self, check: &mut Typing<'_, 's>) -> Rule<Self::Step> {
        self.asking.taken(check, self.answered)
    }
}

impl<K> crate::kernel::steps::waiting::sealed::Sealed for BranchWaits<K> {}

impl crate::kernel::steps::waiting::sealed::Sealed for OfMatch {}

impl SplitKind for OfMatch {
    type Ends = MatchEnds;

    fn branch_type<'s>(
        &self,
        check: &mut Typing<'_, 's>,
        environment: Environment,
        at: Value,
    ) -> Rule<Value> {
        self.motive.at(check, environment, at)
    }

    fn ends<'s>(split: Box<Split<Self>>, check: &mut Typing<'_, 's>) -> Rule<MatchEnds> {
        check.count_kept_mut().branches_end();
        check
            .count_kept_mut()
            .subject_fits(split.taken, split.fitting as u32);
        if split.kind.owes {
            return Respecting::begin(split, check);
        }
        Ok(MatchEnds::Typed((*split).typed_match(check, None)?))
    }
}

impl<'s> Split<OfMatch> {
    /// The `match` typed, of the motive at the scrutinee, its node
    /// written with what a class of a quotient owes: the branch of its
    /// class and the proof, where it owes one.
    fn typed_match(
        self,
        check: &mut Typing<'_, 's>,
        respecting: Option<(Branch, Branch)>,
    ) -> Rule<Typed> {
        let type_ = self
            .kind
            .branch_type(check, self.environment, self.scrutinee)?;
        let held = check.kept.held_mut().branches_end(self.kind.held_before);
        let holding = crate::kernel::termination::holds::Holding::joined(held);
        let node = self.node.ok_or(Wrong::malformed())?;
        let Split {
            scrutinee_term,
            written,
            otherwise,
            kind: OfMatch { motive_branch, .. },
            ..
        } = self;
        let arms = match respecting {
            Some((class, respects)) => luminus_terms::ArmsBound::Quotient { class, respects },
            None => luminus_terms::ArmsBound::Constructors {
                branches: written.into_iter().collect(),
                default: otherwise,
            },
        };
        Ok(
            check.typed(node, type_, holding, |builder| match motive_branch {
                Some(motive) => builder
                    .case(luminus_terms::CaseBound {
                        scrutinee: scrutinee_term,
                        motive,
                        arms,
                    })
                    .term(),
                None => scrutinee_term.term(),
            }),
        )
    }
}

impl<'s> Respecting {
    /// What a `match` on a class of a quotient owes where its type is no
    /// proposition: for two values `a` and `b` and a proof that they are
    /// related, the branch at `a`, seen at the type of the `match` at the
    /// class of `b`, equals the branch at `b`. The rule reads the branch
    /// it wrote at each value, or asks it where it wrote none, then asks
    /// the proof, whose type is the `Equal` of the two. Every part stands
    /// where nothing is counted, and no value reads the proof: a `match`
    /// on a class takes its branch as on any constructor (Lean,
    /// `quot.cpp`, `quot_reduce_rec`).
    ///
    /// Where the type of the `match` does not depend on the class, the
    /// cast is between two types that convert and is its value, which
    /// gives the plain form of the rule.
    fn begin(split: Box<Split<OfMatch>>, check: &mut Typing<'_, 's>) -> Rule<MatchEnds> {
        let [class] = split.constructors[..] else {
            return Err(Wrong::malformed().into());
        };
        let first = split.written.first().map(|(_, branch)| *branch);
        let given = split.former.given();
        let argument = |check: &Typing<'_, 's>, position| {
            check
                .machine
                .region()
                .argument(given, position)
                .ok_or(Wrong::malformed())
        };
        let of = argument(check, 0)?;
        let related = argument(check, 1)?;
        let parameters: Vec<_> = (0..given.count())
            .map(|position| argument(check, position))
            .collect::<Result<_, _>>()?;
        let (one, other) = (
            check.machine.values().local(of),
            check.machine.values().local(of),
        );
        let pair = check.converting().values(&[one.into(), other.into()]);
        let related = check.machine.applied(check.writer, related, pair)?;
        let proof = check.machine.values().local(related);
        let names = [one, other, proof];
        let frame = check.machine.values().frame(split.environment, 3);
        for (position, name) in names.iter().enumerate() {
            check
                .machine
                .values()
                .give_in_frame(frame, position as u32, *name);
        }
        let inside = Environment::of(split.environment, frame, 3);
        check.count_kept_mut().enter_type();
        for name in names {
            check.counting().bound(name, Some(Class::Ghost), None, 0);
        }
        let respecting = Self {
            split,
            names,
            inside,
            parameters,
            class,
            first,
            sides: Vec::with_capacity(2),
        };
        Box::new(respecting).next_side(check)
    }

    /// The branch at the next value, read where the rule wrote it and
    /// asked otherwise; once both are known, the proof is asked.
    fn next_side(mut self: Box<Self>, check: &mut Typing<'_, 's>) -> Rule<MatchEnds> {
        while self.sides.len() < 2 {
            let value = Value::from(self.names[self.sides.len()]);
            let mut arguments = self.parameters.clone();
            arguments.push(value);
            let arguments = check.converting().values(&arguments);
            let at_class = check
                .machine
                .member_at(check.writer, RigidNode::new(self.class, Some(arguments)))?;
            let type_ = self
                .split
                .kind
                .branch_type(check, self.split.environment, at_class)?;
            let Some(written) = self.first else {
                let asking = AskingBranchAt {
                    respecting: self,
                    value,
                    type_,
                };
                return Ok(MatchEnds::AsksBranchAt(InAttempt::made(
                    &*check.work,
                    asking,
                )));
            };
            let branch = check.branch_at(written, self.split.environment, &[value])?;
            self.sides.push((type_, branch));
        }
        let [(from, left), (to, right)] = [self.sides[0], self.sides[1]];
        let equation = Equation {
            left: check.converting().cast_value(from, to, left),
            right,
            left_type: to,
            right_type: to,
        };
        let node = self.split.node.ok_or(Wrong::malformed())?;
        let opened = check.open_branch::<Refusal>(node, &self.names, &[])?;
        check.writer.stand_in(node, self.inside);
        let asking = AskingRespects {
            respecting: self,
            equation,
            opened,
        };
        Ok(MatchEnds::AsksRespects(InAttempt::made(
            &*check.work,
            asking,
        )))
    }
}

impl AskingBranchAt {
    /// The value the branch is asked at, for its field.
    #[must_use]
    pub(crate) fn field(&self) -> Value {
        self.value
    }

    /// The environment of the `match`.
    #[must_use]
    pub(crate) fn environment(&self) -> Environment {
        self.respecting.split.environment
    }
}

impl<'s> InAttempt<AskingBranchAt> {
    /// The value of the branch at the value asked.
    ///
    /// # Errors
    ///
    /// What comes after.
    pub(crate) fn answer(self, check: &mut Typing<'_, 's>, branch: Value) -> Rule<MatchEnds> {
        let asking = self.taken(&*check.work)?;
        let mut respecting = asking.respecting;
        respecting.sides.push((asking.type_, branch));
        respecting.next_side(check)
    }
}

impl AskingRespects {
    /// The environment the proof is under: the two values and the proof
    /// that they are related.
    #[must_use]
    pub(crate) fn inside(&self) -> Environment {
        self.respecting.inside
    }

    /// The two values and the proof that they are related.
    #[must_use]
    pub fn names(&self) -> [Local; 3] {
        self.respecting.names
    }

    /// What the proof is to be the `Equal` of.
    #[must_use]
    pub fn equation(&self) -> &Equation {
        &self.equation
    }
}

impl<'s> InAttempt<AskingRespects> {
    /// The proof, typed under the three names.
    ///
    /// # Errors
    ///
    /// `Misplaced`, `HypothesisType` where it proves another equation,
    /// and the unknown its type waits on.
    pub fn answer(self, check: &mut Typing<'_, 's>, proof: Typed) -> Rule<MatchEnds> {
        let AskingRespects {
            respecting,
            equation,
            opened,
        } = self.taken(&*check.work)?;
        let Respecting { split, first, .. } = *respecting;
        let node = split.node.ok_or(Wrong::malformed())?;
        check.writer.stand_in(node, split.environment);
        check.take(&proof)?;
        check.states_equation(proof.type_(), &equation)?;
        let written = check.close_branch(opened, &[], &proof);
        check.count_kept_mut().leave();
        // Where the node is written, the branch of the class was too.
        Ok(MatchEnds::Typed(
            (*split).typed_match(check, first.zip(written))?,
        ))
    }
}

impl crate::kernel::steps::waiting::sealed::Sealed for OfTake {}

impl SplitKind for OfTake {
    type Ends = InAttempt<Rest>;

    fn branch_type<'s>(
        &self,
        check: &mut Typing<'_, 's>,
        environment: Environment,
        at: Value,
    ) -> Rule<Value> {
        self.motive.at(check, environment, at)
    }

    fn ends<'s>(split: Box<Split<Self>>, check: &mut Typing<'_, 's>) -> Rule<InAttempt<Rest>> {
        Ok(InAttempt::made(&*check.work, Rest { split }))
    }
}

impl<'s> InAttempt<Rest> {
    /// The rest of the sequence is the branch of the constructor taken:
    /// what its unification defines is in force, and its fields are the
    /// next names of the sequence, each named as `names` says, then each
    /// hypothesis, asked in turn.
    ///
    /// # Errors
    ///
    /// `NeverFits` where the constructor does not fit the type of the
    /// value, and the unknown its indices wait on.
    // tidy(decides bound_equations): the rule, at a statement that takes a value apart
    pub fn bind(
        self,
        check: &mut Typing<'_, 's>,
        sequence: &mut InAttempt<crate::kernel::scope::Sequence>,
        names: Vec<Option<Name>>,
    ) -> Rule<RestStep> {
        let split = self.taken(&*check.work)?.split;
        let sequence = sequence.open(&*check.work)?;
        let before = check.converting().refinement();
        let constructor = split.kind.constructor;
        let mention = *constructor
            .item(&split.constructors)
            .ok_or(Wrong::BranchCount)?;
        let fitted = check.converting().fit::<Refusal>(
            split.former,
            mention,
            split.scrutinee_type,
            split.scrutinee,
            split.environment,
        )?;
        let Some(Fitted {
            constructed,
            left,
            defined,
            typed,
        }) = fitted
        else {
            return Err(Wrong::NeverFits.into());
        };
        check
            .count_kept_mut()
            .subject_fits(split.taken, split.fitting as u32);
        check.count_kept_mut().branch_begins();
        for (local, value) in defined {
            check.count_kept_mut().refined(local, value);
        }
        // What follows is checked against the motive at the constructor
        // over the names the statement binds, as the branch of a `match`
        // is; where an equation of the indices is left the constructor is
        // not known to have the type of the value, and the motive is read
        // at the value itself.
        let follows = match split.kind.motive {
            Motive::Constant(_) => None,
            Motive::Family(_) => {
                let at = if typed {
                    constructed.value
                } else {
                    split.scrutinee
                };
                Some(split.kind.motive.at(check, split.environment, at)?)
            }
        };
        // How many names the statement binds is known here and not
        // before: its fields, and one for each equation left.
        let equations = check.bound_equations(&left)?;
        let fields = constructed.fields.len();
        check.room_in(&mut sequence.names, fields + equations.len());
        let mut bound = Vec::with_capacity(fields + equations.len());
        for (field, (variable, mark)) in constructed.fields.iter().enumerate() {
            check.give_value(sequence.names_mut(), *variable)?;
            check.counting().bound_out_of(
                *variable,
                *mark,
                (split.taken, field as u32),
                split.scrutinee,
            );
            bound.push(*variable);
        }
        let binding = BindingRest {
            split,
            follows,
            before,
            fields,
            bound,
            equations,
            names,
        };
        Box::new(binding).next(check, sequence)
    }
}

impl<'s> BindingRest {
    /// The next hypothesis, asked; once each is bound, the statement is
    /// written, a binder for each name and the type of each hypothesis
    /// under the names before it.
    fn next(
        self: Box<Self>,
        check: &mut Typing<'_, 's>,
        sequence: &mut crate::kernel::scope::Sequence,
    ) -> Rule<RestStep> {
        if self.bound.len() < self.fields + self.equations.len() {
            check.count_kept_mut().enter_type();
            let inside = sequence.inside();
            let asking = AskingRest {
                taking: self,
                inside,
            };
            return Ok(RestStep::AsksHypothesis(InAttempt::made(
                &*check.work,
                asking,
            )));
        }
        let Self {
            split,
            follows,
            before,
            fields,
            bound,
            names,
            ..
        } = *self;
        if let Some(follows) = follows {
            let follows = check.expected(follows);
            sequence.continues_at(follows);
        }
        let held_before = split.kind.held_before;
        if sequence.writes() {
            let mut named = Vec::with_capacity(fields);
            let mut hypotheses = Vec::with_capacity(bound.len() - fields);
            let mut naming = Vec::with_capacity(bound.len());
            for (position, variable) in bound.iter().enumerate() {
                // A hypothesis's type stands under the names before it.
                let type_ = match position >= fields {
                    true => {
                        let local = *variable;
                        let type_ = check.machine.region()[local].type_();
                        Some(check.write_back(type_, Value::sort(None), &naming)?)
                    }
                    false => None,
                };
                let name = check.named_in(sequence, names.get(position).copied().flatten());
                match type_ {
                    Some(type_) => hypotheses.push((name, type_)),
                    None => named.push(name),
                }
                {
                    naming.push((
                        *variable,
                        check.writer.depth().innermost().expect("a binder is open"),
                    ));
                }
            }
            let Split {
                scrutinee_term,
                written,
                otherwise,
                kind:
                    OfTake {
                        constructor,
                        motive_branch,
                        ..
                    },
                ..
            } = *split;
            // No branch of the constructor taken was walked (`next_branch`).
            let take = luminus_terms::TakeBound::new(
                scrutinee_term,
                motive_branch.ok_or(Wrong::malformed())?,
                written.into_iter().collect(),
                otherwise,
                luminus_terms::RestBound {
                    constructor,
                    fields: named,
                    hypotheses,
                },
            )
            .map_err(|_| Wrong::BranchCount)?;
            sequence.push_written(luminus_terms::Bound::Case(take));
        }
        sequence
            .opened
            .push(crate::kernel::scope::Opened::Taking(Taking {
                before,
                held_before,
            }));
        Ok(RestStep::Bound(bound))
    }
}

impl AskingRest {
    /// The hypothesis asked.
    #[must_use]
    pub fn hypothesis(&self) -> Hypothesis<'_> {
        let position = self.taking.bound.len() - self.taking.fields;
        Hypothesis {
            arm: Arm::Constructor(self.taking.split.kind.constructor),
            position,
            stated: Stated::Equation(&self.taking.equations[position]),
            inside: self.inside,
        }
    }
}

impl<'s> InAttempt<AskingRest> {
    /// The type the statement states for the hypothesis.
    ///
    /// # Errors
    ///
    /// `FieldCount` where it states none, `HypothesisType` where it
    /// states another, and what comes after.
    pub fn answer(
        self,
        check: &mut Typing<'_, 's>,
        sequence: &mut InAttempt<crate::kernel::scope::Sequence>,
        stated: Option<Value>,
    ) -> Rule<RestStep> {
        let mut taking = self.taken(&*check.work)?.taking;
        let sequence = sequence.open(&*check.work)?;
        check.count_kept_mut().leave();
        let position = taking.bound.len() - taking.fields;
        let equation = *taking.equations.get(position).ok_or(Wrong::malformed())?;
        let stated = stated.ok_or(Wrong::FieldCount)?;
        check.states_equation(stated, &equation)?;
        let variable = check.hypothesis_bound(stated);
        check.give_value(sequence.names_mut(), variable)?;
        taking.bound.push(variable);
        taking.next(check, sequence)
    }
}

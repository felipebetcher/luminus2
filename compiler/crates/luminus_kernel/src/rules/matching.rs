//! The rule of a `match`, and of the statement of a sequence that takes a
//! value apart (`language/syntax.md`, `match`; Blocks, Patterns in a
//! binding).
//!
//! The kernel's `match` refines. For each constructor the indices of the
//! type of the scrutinee are unified with those the constructor fixes,
//! then the scrutinee with the constructor over its fields (`unify.rs`):
//! a constructor that does not fit needs no branch, and the branch of
//! one that fits is checked with the variables the unification defined
//! in force (`value.rs`, Refinements), against the motive at the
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
//! has no search, each of its steps is an equivalence, and both runs of
//! the rules take it.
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
//! variables and nothing refined, and it never returns, since no value
//! reaches it. So a call that is no term stands in it as in any branch,
//! a value used once is used at most once in it, and what it leaves owes
//! nothing and joins no other branch (`language/syntax.md`, Match).
//!
//! **The hypotheses of a branch.** A branch binds its fields, then one
//! erased variable for each equation its unification left, of type
//! `Equal(T, left, right)`: the scrutinee against the constructor is the
//! last equation, so it is among them where the scrutinee is no variable
//! the branch could define. An equation whose two sides have two types is
//! no hypothesis. A branch for a constructor that does not fit binds the
//! equations its unification began with, which contradict. The term
//! states the type of each hypothesis, since the rules reach `Equal` only
//! through a mention; the rule checks that what is stated is the known
//! `Equal` at the type and the sides of its own equation, so a term binds
//! no hypothesis the unification does not give.
//!
//! **Taking apart in a sequence.** `pattern = e else { ... };` is a
//! `match` whose branch for the pattern is the rest of the block. Its
//! statement binds the fields as names of the sequence and leaves the
//! refinement in force to the end of the sequence, so a block of many
//! such statements is one frame and one level of nesting. The other
//! branches give the value of the sequence, whose type is so the type
//! expected of it: a sequence that takes a value apart is checked against
//! a type and never has its type found.
//!
//! **As a value.** Each rule is a value its driver advances (`call.rs`,
//! the top). A `match` asks its motive (`AskingMotive`), a statement the
//! type of its sequence (`AskingStated`); then both are one `Split`: each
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
//! for a branch. Space: the fields of each branch.

use luminus_terms::{Branch, Class, Declaration, Known, Name, Term, Variable};

use crate::rules::check::Check;
use crate::rules::count::{Subject, SubjectKind};
use crate::rules::evaluate::Arm;
use crate::rules::mentions::{Mentions, Met, Walk};
use crate::rules::run::{Conversion, Part, Refusal, Run, Wrong};
use crate::rules::typed::{Expected, Over, Typed, Writing};
use crate::rules::typing::{StatementAt, Telescope};
use crate::rules::undecided::{Compared, GoesOn, Next, Waiting};
use crate::rules::unify::{Equation, Fit};
use crate::rules::value::{
    Arguments, Environment, Frame, Global, Mention, Refinement, RigidNode, Value,
};

/// A branch a rule asks its driver to check.
#[derive(Debug)]
pub struct Offer<'a, U> {
    /// The constructor of the branch, or the default branch.
    pub arm: Arm,
    /// The environment of the branch: its fields, then its hypotheses,
    /// inside that of the `match`.
    pub inside: Environment,
    /// The fields the branch binds, each a variable, or what the
    /// unification defined it as.
    pub fields: &'a [Value<U>],
    /// The hypotheses the branch binds after its fields, each a
    /// variable whose type is an `Equal`: one for each equation the
    /// unification left, or, for a constructor that does not fit, for
    /// each equation it began with.
    pub hypotheses: &'a [Value<U>],
    /// The type the branch has.
    pub expected: Expected<U>,
    /// Whether the constructor does not fit, so that the branch is no
    /// code.
    pub dead: bool,
    /// The scrutinee, to the default branch: the branch does not take it
    /// apart, so the use the `match` made of it is the branch's to make
    /// (`default_begins`). None to the branch of a constructor.
    pub given_back: Option<Typed<U>>,
}

/// The motive a driver answers for a `match`: the type expected of it,
/// whatever the scrutinee, or a family typed under the variable the
/// rule gave.
#[derive(Debug)]
pub enum Motive<U> {
    Constant(Expected<U>),
    Family(Typed<U>),
}

/// A branch a driver answers: the names of its fields, and its body,
/// typed at the type the branch has.
#[derive(Debug)]
pub struct BranchPart<U> {
    pub names: Vec<Option<Name>>,
    pub body: Typed<U>,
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
pub struct Hypothesis<'a, U> {
    /// The branch it is of.
    pub arm: Arm,
    /// Its number among the hypotheses of the branch.
    pub position: usize,
    /// What it says.
    pub stated: Stated<'a, U>,
    /// The environment of the names the branch binds before it.
    pub inside: Environment,
}

/// What a hypothesis of a branch says.
#[derive(Debug)]
pub enum Stated<'a, U> {
    /// Of a branch of a constructor: the two values are equal, each with
    /// its type, `Equal(left, right)`.
    Equation(&'a Equation<U>),
    /// Of the default branch: the scrutinee is no value of a constructor
    /// that has a branch of its own, `function (fields, Equal(scrutinee,
    /// .C(fields))) -> Empty`, of the tuples of the indices and the value
    /// where the type has an index.
    Excluded(Exclusion<U>),
}

/// That the scrutinee of a default branch is no value of a constructor
/// (`Stated::Excluded`): read by `Check::excluded_fields` and
/// `Check::excluded_value`.
#[derive(Clone, Copy, Debug)]
pub struct Exclusion<U> {
    former: RigidNode,
    constructor: Mention,
    pub scrutinee: Value<U>,
    pub scrutinee_type: Value<U>,
}

/// Of an exclusion of a `type` with an index: the binders of the indices
/// of its former, its parameters given, and the indices of the type of
/// the scrutinee.
pub type IndexedExclusion<U> = (Telescope, Vec<Value<U>>);

/// A statement that took a value apart, until the end of its sequence
/// (`Check::take_ends`): the refinement in force before it, and where
/// what its other branches hold that may not end begins among the
/// holdings of branches (`Recursion::branch_held`).
#[derive(Debug)]
#[must_use]
pub struct Taking<U> {
    before: Option<Refinement<U>>,
    held_before: usize,
}

/// What a rule does with a constructor of a split.
enum Entry<U> {
    /// It does not fit and has no branch.
    Omitted,
    /// It fits and has no branch.
    Missing,
    /// Its branch is entered, with the equations its hypotheses may
    /// state.
    Branch(Entering<U>, Vec<Equation<U>>),
}

/// The `match` before its branches: the rule asks the motive under one
/// binder of the type of the scrutinee, whose position is entered
/// (`Check::eliminate`).
#[must_use]
pub struct AskingMotive<'s, R: Run<'s>> {
    split: Box<Split<'s, R, ()>>,
    inside: Environment,
    variable: Value<R::Unknown>,
    motive_variable: Option<Variable>,
}

/// A statement that takes a value apart, before its other branches: the
/// rule asks the type of the sequence it states, whose position is
/// entered (`Check::take_statement`).
#[must_use]
pub struct AskingStated<'s, R: Run<'s>> {
    split: Box<Split<'s, R, Stating<R::Unknown>>>,
}

/// What a statement that takes a value apart holds before the type it
/// states is taken: where the statement stands, and the value as a
/// subject of the count.
pub struct Stating<U> {
    constructor: u32,
    expected: Value<U>,
    at: StatementAt,
    subject: Subject,
}

/// Where a statement that takes a value apart waits: the type it states
/// against the type expected of its sequence.
pub struct StatedWaits<'s, R: Run<'s>> {
    split: Box<Split<'s, R, Stating<R::Unknown>>>,
    stated: Typed<R::Unknown>,
}

/// The branches of a `match`, or the other branches of a statement that
/// takes a value apart, in work: each constructor asked in turn, then the
/// default branch, each with its hypotheses and its body. `K` is the
/// rule (`OfMatch`, `OfTake`), which says the type a branch has and what
/// the rule does once each branch is checked.
pub struct Split<'s, R: Run<'s>, K> {
    /// The node of the rule, where it writes its branches; none for the
    /// branches of a statement in a sequence that writes nothing.
    node: Option<Over<'s, R>>,
    environment: Environment,
    scrutinee_type: Value<R::Unknown>,
    scrutinee: Value<R::Unknown>,
    scrutinee_term: Term,
    /// The scrutinee as a subject of the count.
    taken: Option<u32>,
    former: RigidNode,
    constructors: Vec<Mention>,
    own: Vec<u32>,
    default: bool,
    /// The constructor a statement takes the value apart by: the rest
    /// of its sequence is its branch.
    but: Option<u32>,
    /// The constructors asked in turn, and how many were; one past them
    /// is the default branch.
    numbers: Vec<u32>,
    next: usize,
    written: Vec<(u32, Branch)>,
    otherwise: Option<Branch>,
    fitting: usize,
    kind: K,
}

/// A branch being entered: its arm, the refinement in force before it,
/// which its end puts back, what it binds, and the value the type it has
/// is read at.
struct Entering<U> {
    arm: Arm,
    before: Option<Refinement<U>>,
    fields: Vec<Value<U>>,
    hypotheses: Vec<Value<U>>,
    inside: Environment,
    at: Value<U>,
    dead: bool,
}

/// A branch whose hypotheses are asked in turn: in a frame after
/// `offset` names, its fields.
struct Binding<U> {
    entering: Entering<U>,
    says: Says<U>,
    frame: Frame,
    offset: u32,
}

/// What each hypothesis of a branch says.
enum Says<U> {
    /// Of the branch of a constructor: the equations its unification
    /// left.
    Equations(Vec<Equation<U>>),
    /// Of the default branch: each constructor with a branch of its own.
    Exclusions(Vec<Exclusion<U>>),
}

impl<U> Says<U> {
    fn len(&self) -> usize {
        match self {
            Self::Equations(equations) => equations.len(),
            Self::Exclusions(exclusions) => exclusions.len(),
        }
    }
}

/// A rule whose branches a `Split` asks: a `match`, or a statement that
/// takes a value apart. Sealed.
pub trait SplitKind<'s, R: Run<'s>>: crate::rules::undecided::sealed::Sealed + Sized {
    /// What the rule answers once each branch is checked.
    type Ends;

    /// The type a branch has, where the value taken apart is `at`.
    ///
    /// # Errors
    ///
    /// What reading the motive refuses.
    fn branch_type(
        &self,
        check: &mut Check<'s, R>,
        environment: Environment,
        at: Value<R::Unknown>,
    ) -> Rule<'s, Value<R::Unknown>, R>;

    /// Once each branch is checked.
    ///
    /// # Errors
    ///
    /// What the rule refuses there.
    fn ends(split: Box<Split<'s, R, Self>>, check: &mut Check<'s, R>) -> Rule<'s, Self::Ends, R>;
}

/// A `match` whose motive is answered: the motive, the branch it is
/// written as, whether a class of a quotient owes a proof, and where the
/// holdings of its branches begin.
pub struct OfMatch<U> {
    motive: Motive<U>,
    motive_branch: Option<Branch>,
    owes: bool,
    held_before: usize,
}

/// A statement that takes a value apart: the constructor it takes, the
/// type expected of its sequence, which each other branch has, and the
/// terms of the value and of the type it states.
pub struct OfTake<U> {
    constructor: u32,
    expected: Value<U>,
    type_term: Term,
    /// Where what the other branches hold begins among the holdings of
    /// branches.
    held_before: usize,
}

/// What a step of the branches of a `match`, or of a statement that
/// takes a value apart, answers.
#[must_use]
pub enum SplitStep<'s, R: Run<'s>, K: SplitKind<'s, R>> {
    /// The type a branch states for one of its hypotheses, asked where
    /// nothing is counted.
    AsksHypothesis(AskingHypothesis<'s, R, K>),
    /// A branch, under the refinement of its constructor, in force while
    /// the driver walks it and ended by the next step.
    AsksBranch(AskingBranch<'s, R, K>),
    /// The comparison of the type of a branch is blocked.
    Waits(Box<Waiting<R::Unknown, BranchWaits<'s, R, K>>>),
    /// Each branch is checked.
    Ends(K::Ends),
}

/// The rule asks the type a branch states for a hypothesis.
#[must_use]
pub struct AskingHypothesis<'s, R: Run<'s>, K> {
    split: Box<Split<'s, R, K>>,
    binding: Box<Binding<R::Unknown>>,
}

/// The rule asks a branch: the refinement of its constructor is in force
/// and its fields and hypotheses are bound.
#[must_use]
pub struct AskingBranch<'s, R: Run<'s>, K> {
    split: Box<Split<'s, R, K>>,
    offered: Box<Offered<'s, R>>,
}

/// A branch offered: what it binds, the type it has, the node it is
/// written in and the binders opened there, and the scrutinee given back
/// to the default branch.
struct Offered<'s, R: Run<'s>> {
    entering: Entering<R::Unknown>,
    expected: Expected<R::Unknown>,
    node: Option<Over<'s, R>>,
    opened: Option<Opened>,
    given_back: Option<Typed<R::Unknown>>,
}

/// Where a branch waits: the step that asked it, and what was given.
pub struct BranchWaits<'s, R: Run<'s>, K> {
    asking: AskingBranch<'s, R, K>,
    answered: BranchPart<R::Unknown>,
}

/// What a `match` answers once each branch is checked: what a class of
/// a quotient owes, or the `match` typed.
#[must_use]
pub enum MatchEnds<'s, R: Run<'s>> {
    /// The branch of the class at a value, where the rule did not write
    /// it: a run that reads a finished term.
    AsksBranchAt(AskingBranchAt<'s, R>),
    /// The proof that the branch gives one value for related values.
    AsksRespects(AskingRespects<'s, R>),
    Typed(Typed<R::Unknown>),
}

/// What a `match` on a class of a quotient owes, in work: the two values
/// and the proof that they are related, under which the proof is asked,
/// and for each value given, the type of the `match` at its class and
/// the branch at it.
pub struct Respecting<'s, R: Run<'s>> {
    split: Box<Split<'s, R, OfMatch<R::Unknown>>>,
    names: [Value<R::Unknown>; 3],
    inside: Environment,
    parameters: Vec<Value<R::Unknown>>,
    class: Mention,
    first: Option<Branch>,
    sides: Vec<Side<R::Unknown>>,
}

/// A value related to another under a class of a quotient: the type of
/// the `match` at its class, and the branch at it.
type Side<U> = (Value<U>, Value<U>);

/// The rule asks the branch of the class at a value, in the environment
/// of the `match`.
#[must_use]
pub struct AskingBranchAt<'s, R: Run<'s>> {
    respecting: Box<Respecting<'s, R>>,
    value: Value<R::Unknown>,
    type_: Value<R::Unknown>,
}

/// The rule asks the proof that the branch gives one value for related
/// values, under the two values and the proof that they are related: its
/// type is to be the `Equal` of `equation`, the branch at the first, cast
/// to the type of the `match` at the class of the second, and the branch
/// at the second. It stands where nothing is counted.
#[must_use]
pub struct AskingRespects<'s, R: Run<'s>> {
    respecting: Box<Respecting<'s, R>>,
    equation: Equation<R::Unknown>,
    opened: Option<Opened>,
}

/// A statement that takes a value apart, its other branches checked: the
/// rest of its sequence is the branch of its constructor, whose fields
/// and hypotheses are names of the sequence (`Rest::bind`).
#[must_use]
pub struct Rest<'s, R: Run<'s>> {
    split: Box<Split<'s, R, OfTake<R::Unknown>>>,
}

/// What binding the rest of a sequence as the branch of a constructor
/// answers: a hypothesis it asks, or what it bound.
#[must_use]
pub enum RestStep<'s, R: Run<'s>> {
    /// The type the statement states for a hypothesis of its
    /// constructor, asked where nothing is counted.
    AsksHypothesis(AskingRest<'s, R>),
    /// The names bound, each field and then each hypothesis; the
    /// statement is written, and what was learned holds to the end of
    /// the sequence (`Check::take_ends`).
    Bound(Vec<Value<R::Unknown>>),
}

/// The rule asks a hypothesis of the constructor a statement takes.
#[must_use]
pub struct AskingRest<'s, R: Run<'s>> {
    taking: Box<BindingRest<'s, R>>,
    inside: Environment,
}

/// The rest of a sequence being bound as the branch of a constructor:
/// the refinement in force before it, the names bound and to bind, the
/// equations left, and the names the driver gives them.
struct BindingRest<'s, R: Run<'s>> {
    split: Box<Split<'s, R, OfTake<R::Unknown>>>,
    before: Option<Refinement<R::Unknown>>,
    fields: usize,
    bound: Vec<Value<R::Unknown>>,
    equations: Vec<Equation<R::Unknown>>,
    names: Vec<Option<Name>>,
}

/// A constructor that fits the type of a scrutinee.
pub(crate) struct Fitted<U> {
    pub(crate) constructed: Constructed<U>,
    /// The equations left, in order.
    left: Vec<Equation<U>>,
    /// The variables the unification defined, which are in force.
    defined: Vec<(crate::rules::value::Local<U>, Value<U>)>,
    /// Whether the constructor is known to have the type of the
    /// scrutinee: no equation of their indices is left.
    typed: bool,
}

/// A constructor over variables for its fields.
pub(crate) struct Constructed<U> {
    pub(crate) value: Value<U>,
    /// The type the constructor gives there.
    pub(crate) type_: Value<U>,
    /// The fields inside the environment given.
    pub(crate) inside: Environment,
    /// The variables, each with the mark of its field.
    pub(crate) fields: Vec<(Value<U>, Option<Class>)>,
}

type Rule<'s, T, R> = Result<T, Refusal<<R as Run<'s>>::Unknown>>;

fn refusal<U, E: From<Refusal<U>>>(wrong: Wrong) -> E {
    Refusal::Wrong(wrong).into()
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// Opens, in a writer, a binder for each field and each hypothesis of
    /// a branch, the type of each hypothesis written back first.
    fn open_branch<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        fields: &[Value<R::Unknown>],
        hypotheses: &[Value<R::Unknown>],
    ) -> Result<Option<Opened>, E> {
        if !<R::Writing as Writing>::WRITES || <R::Writing as Writing>::existing(node).is_some() {
            return Ok(None);
        }
        let mut opened = Opened::default();
        // The names a hypothesis type mentions are written as the binders
        // opened here: whoever runs the rules has none of them in scope yet.
        let mut naming = Vec::with_capacity(fields.len() + hypotheses.len());
        for field in fields {
            opened.variables.extend(self.bind_local(node, Some(*field)));
            if let Value::Local(local) = *field {
                naming.push((local, self.run.writing().depth() - 1));
            }
        }
        for hypothesis in hypotheses {
            let Value::Local(local) = *hypothesis else {
                return Err(refusal(Wrong::Malformed));
            };
            let type_ = self.state.region.locals[local.0].type_;
            let written = R::written_back(self, type_, Value::sort(None), &naming);
            opened.hypotheses.push(written.map_err(E::from)?);
            opened
                .variables
                .extend(self.bind_local(node, Some(*hypothesis)));
            naming.push((local, self.run.writing().depth() - 1));
        }
        Ok(Some(opened))
    }

    /// Writes a branch opened, over its body.
    fn close_branch(
        &mut self,
        opened: Option<Opened>,
        names: &[Option<Name>],
        body: &Typed<R::Unknown>,
    ) -> Option<Branch> {
        let opened = opened?;
        let body = self.here(body);
        let named: Vec<(Variable, Option<Name>)> = opened
            .variables
            .iter()
            .enumerate()
            .map(|(at, variable)| (*variable, names.get(at).copied().flatten()))
            .collect();
        Some(
            self.run
                .writing()
                .write_branch(&named, &opened.hypotheses, body),
        )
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
        (constructor, number): (Mention, u32),
        has_branch: bool,
        (scrutinee_type, scrutinee, taken): (Value<R::Unknown>, Value<R::Unknown>, Option<u32>),
        environment: Environment,
    ) -> Rule<'s, Entry<R::Unknown>, R> {
        let arm = Arm::Constructor(number);
        let before = self.state.region.refined();
        let fits = self.fit::<Refusal<R::Unknown>>(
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
            let constructed = self.constructed(former, constructor, environment)?;
            let mut equations = self.index_equations(former, constructed.type_)?;
            equations.push(Equation {
                left: scrutinee,
                right: constructed.value,
                left_type: scrutinee_type,
                right_type: constructed.type_,
            });
            self.unreached_branch_begins();
            let entering = Entering {
                arm,
                before,
                fields: constructed.fields.iter().map(|field| field.0).collect(),
                hypotheses: Vec::new(),
                inside: constructed.inside,
                at: scrutinee,
                dead: true,
            };
            return Ok(Entry::Branch(entering, equations));
        };
        if !has_branch {
            self.state.region.restore(before);
            return Ok(Entry::Missing);
        }
        // No value reaches the branch of a constructor that is never
        // built (rule 5 of Rules): it never returns.
        let never = matches!(
            self.constructor_built(former, number, constructor),
            Ok(crate::rules::built::Built::Never)
        );
        if never {
            self.unreached_branch_begins();
        } else {
            self.branch_begins();
        }
        for (local, value) in defined {
            self.refined(local, value);
        }
        let mut fields = Vec::with_capacity(constructed.fields.len());
        self.branch_fields_begin(constructed.fields.len());
        for (field, (variable, mark)) in constructed.fields.iter().enumerate() {
            self.bound_out_of(*variable, *mark, (taken, field as u32), scrutinee);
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
    /// kernel opens as the equality of the indices and of the values cast
    /// along it (Cockx, Devriese and Piessens's telescopic equality).
    /// Levels aside: an equality is at every level.
    fn states_exclusion(
        &mut self,
        stated: Value<R::Unknown>,
        exclusion: &Exclusion<R::Unknown>,
    ) -> Result<(), Refusal<R::Unknown>> {
        if let Some(unknown) = self.waits_on(stated)? {
            return Err(Refusal::Stuck(unknown));
        }
        let Value::FunctionType(closure) = self.weak_head(stated)? else {
            return Err(Wrong::HypothesisType.into());
        };
        let mut telescope = self.telescope_of(closure)?;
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
            let (stated, own) = (self.parameter(&telescope)?, self.parameter(fields)?);
            let next = self.levels_aside(|check| check.conversion(stated, own))?;
            answer = self.and(answer, next);
            let variable = self.bind(&mut telescope)?;
            self.give(fields, variable)?;
            variables.push(variable);
        }
        let equation = self.parameter(&telescope)?;
        let Some(equality) = self.equality(equation)? else {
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
                let Value::TupleType(closure) = self.weak_head(equality.of)? else {
                    return Err(Wrong::HypothesisType.into());
                };
                let mut tuple = self.telescope_of(closure)?;
                if tuple.count() != indices.len() as u32 + 1 {
                    return Err(Wrong::HypothesisType.into());
                }
                let mut bound = Vec::with_capacity(indices.len());
                for _ in 0..indices.len() {
                    let (stated, own) = (self.parameter(&tuple)?, self.parameter(&family)?);
                    let next = self.levels_aside(|check| check.conversion(stated, own))?;
                    answer = self.and(answer, next);
                    let variable = self.bind(&mut tuple)?;
                    self.give(&mut family, variable)?;
                    bound.push(variable);
                }
                let stated = self.parameter(&tuple)?;
                let own = self.excluded_family(exclusion, &bound)?;
                let next = self.levels_aside(|check| check.conversion(stated, own))?;
                answer = self.and(answer, next);
                let mut left = indices;
                left.push(exclusion.scrutinee);
                let mut right = self.excluded_indices(exclusion, &variables)?;
                right.push(value);
                let left = self.values(&left);
                let right = self.values(&right);
                let (left, right) = (
                    self.state.region.tuple(left),
                    self.state.region.tuple(right),
                );
                [equality.of, left, right]
            }
        };
        for (stated, of) in [
            (equality.of, sides[0]),
            (equality.left, sides[1]),
            (equality.right, sides[2]),
        ] {
            let next = self.levels_aside(|check| check.conversion(stated, of))?;
            answer = self.and(answer, next);
        }
        self.bind(&mut telescope)?;
        let result = self.result(&telescope)?;
        let empty = match self.weak_head(result)? {
            Value::Rigid(rigid) => {
                let rigid = self.state.region.rigids[rigid.0];
                rigid.arguments.is_none()
                    && self.is_known(rigid.global(), |known| known == Known::Empty)
            }
            _ => false,
        };
        match answer {
            Conversion::Equal if empty => Ok(()),
            Conversion::Blocked(blocked) => Err(self.refusal_of(blocked)),
            _ => Err(Wrong::HypothesisType.into()),
        }
    }

    /// The fields of the constructor of an exclusion, at the parameters
    /// of the type of the scrutinee; none where it has none.
    ///
    /// # Errors
    ///
    /// What reading the constructor refuses.
    pub fn excluded_fields(
        &mut self,
        exclusion: &Exclusion<R::Unknown>,
    ) -> Result<Option<Telescope>, Wrong> {
        Ok(self.fields_of(exclusion.former, exclusion.constructor)?.0)
    }

    /// The constructor of an exclusion at the parameters of the type of
    /// the scrutinee and at values for its fields.
    ///
    /// # Errors
    ///
    /// `Malformed` where a parameter has no value.
    pub fn excluded_value(
        &mut self,
        exclusion: &Exclusion<R::Unknown>,
        fields: &[Value<R::Unknown>],
    ) -> Result<Value<R::Unknown>, Wrong> {
        let [mut arguments, _] = self.exclusion_arguments(exclusion)?;
        arguments.extend_from_slice(fields);
        let arguments = (!arguments.is_empty()).then(|| self.values(&arguments));
        Ok(self.state.region.rigid(RigidNode {
            mention: exclusion.constructor,
            arguments,
        }))
    }

    /// The parameters of the type of the scrutinee of an exclusion, and
    /// its indices.
    fn exclusion_arguments(
        &mut self,
        exclusion: &Exclusion<R::Unknown>,
    ) -> Result<[Vec<Value<R::Unknown>>; 2], Wrong> {
        let parameters = self
            .state
            .parameters(&self.run, exclusion.former.global())?;
        let given = exclusion.former.arguments.unwrap_or(Arguments::NONE);
        let mut arguments = Vec::with_capacity(given.count as usize);
        for position in 0..given.count {
            let argument = self.state.region.value(given.start + position);
            arguments.push(argument.ok_or(Wrong::Malformed)?);
        }
        if arguments.len() < parameters as usize {
            return Err(Wrong::Malformed);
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
    pub fn exclusion_indices(
        &mut self,
        exclusion: &Exclusion<R::Unknown>,
    ) -> Result<Option<IndexedExclusion<R::Unknown>>, Wrong> {
        let [parameters, indices] = self.exclusion_arguments(exclusion)?;
        if indices.is_empty() {
            return Ok(None);
        }
        let former = exclusion.former;
        let declared = self.state.declared_type(&self.run, former.mention)?;
        let Value::FunctionType(closure) = self.weak_head(declared)? else {
            return Err(Wrong::Malformed);
        };
        let mut telescope = self.telescope_of(closure)?;
        for parameter in parameters {
            self.give(&mut telescope, parameter)
                .map_err(|_| Wrong::Malformed)?;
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
        exclusion: &Exclusion<R::Unknown>,
        indices: &[Value<R::Unknown>],
    ) -> Result<Value<R::Unknown>, Wrong> {
        let [mut arguments, _] = self.exclusion_arguments(exclusion)?;
        arguments.extend_from_slice(indices);
        let arguments = (!arguments.is_empty()).then(|| self.values(&arguments));
        Ok(self.state.region.rigid(RigidNode {
            arguments,
            ..exclusion.former
        }))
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
        exclusion: &Exclusion<R::Unknown>,
        fields: &[Value<R::Unknown>],
    ) -> Result<Vec<Value<R::Unknown>>, Wrong> {
        let parameters = self
            .state
            .parameters(&self.run, exclusion.former.global())?;
        let (telescope, declared) = self.fields_of(exclusion.former, exclusion.constructor)?;
        let result = match telescope {
            Some(mut telescope) => {
                for &field in fields {
                    self.give(&mut telescope, field)
                        .map_err(|_| Wrong::Malformed)?;
                }
                self.result(&telescope).map_err(|_| Wrong::Malformed)?
            }
            None => declared,
        };
        let Value::Rigid(rigid) = self.weak_head(result)? else {
            return Err(Wrong::Malformed);
        };
        let given = self.state.region.rigids[rigid.0]
            .arguments
            .unwrap_or(Arguments::NONE);
        (parameters..given.count)
            .map(|position| {
                self.state
                    .region
                    .value(given.start + position)
                    .ok_or(Wrong::Malformed)
            })
            .collect()
    }

    /// The equations that are hypotheses: those whose two sides have one
    /// type, as the types stand.
    fn one_typed(
        &mut self,
        equations: &[Equation<R::Unknown>],
    ) -> Result<Vec<Equation<R::Unknown>>, Wrong> {
        let mut kept = Vec::with_capacity(equations.len());
        for equation in equations {
            let (left, right) = (equation.left_type, equation.right_type);
            if self.levels_aside(|check| check.converts_as_it_stands(left, right))? {
                kept.push(*equation);
            }
        }
        Ok(kept)
    }

    /// Refuses unless a type is the known `Equal` at the type and the two
    /// sides of an equation, levels aside: an equality is at every level.
    fn states_equation(
        &mut self,
        stated: Value<R::Unknown>,
        equation: &Equation<R::Unknown>,
    ) -> Result<(), Refusal<R::Unknown>> {
        if let Some(unknown) = self.waits_on(stated)? {
            return Err(Refusal::Stuck(unknown));
        }
        let Some(equality) = self.equality(stated)? else {
            return Err(Wrong::HypothesisType.into());
        };
        let mut answer = Conversion::Equal;
        for (stated, of) in [
            (equality.of, equation.left_type),
            (equality.left, equation.left),
            (equality.right, equation.right),
        ] {
            let next = self.levels_aside(|check| check.conversion(stated, of))?;
            answer = self.and(answer, next);
        }
        match answer {
            Conversion::Equal => Ok(()),
            Conversion::Blocked(blocked) => Err(self.refusal_of(blocked)),
            Conversion::Apart(_) => Err(Wrong::HypothesisType.into()),
        }
    }

    /// The `type` a value taken apart is of, and its constructors: a
    /// `type` that is no record.
    fn taken_apart<E: From<Refusal<R::Unknown>>>(
        &mut self,
        type_: Value<R::Unknown>,
    ) -> Result<(RigidNode, Vec<Mention>), E> {
        let former = match self.weak_head(type_).map_err(refusal)? {
            Value::Rigid(rigid) => self.state.region.rigids[rigid.0],
            other => return Err(self.refuse(other, Wrong::NotAnInductive).into()),
        };
        let Some(Declaration::Former { parameters, .. }) =
            self.state
                .declaration(&self.run, former.global(), Part::Kind)
        else {
            return Err(refusal(Wrong::NotAnInductive));
        };
        let constructors = self.state.constructor_mentions(&self.run, former.mention);
        let given = former.arguments.map_or(0, |given| given.count);
        // A record is read by its fields. A class of a quotient is no
        // record: a `match` alone reads its value.
        let quotient = self.is_known(former.global(), |known| {
            matches!(known, luminus_terms::Known::Quotient { .. })
        });
        if constructors.len() == 1 && given == parameters && !quotient {
            return Err(refusal(Wrong::RecordMatched));
        }
        Ok((former, constructors))
    }

    /// How many constructors of a type fit it, by the unification of its
    /// indices, and can be built (`built.rs`): what rule 5 asks of a
    /// `match` that runs on a value with no tag. Nothing stays defined.
    /// O(the constructors), each one unification, and the walk of their
    /// fields.
    pub(crate) fn fitting(
        &mut self,
        type_: Value<R::Unknown>,
        environment: Environment,
    ) -> Result<u32, Refusal<R::Unknown>> {
        let Value::Rigid(rigid) = self.weak_head(type_)? else {
            return Err(Wrong::NotAnInductive.into());
        };
        let former = self.state.region.rigids[rigid.0];
        let built = self.constructors_built(former)?;
        let mut fitting = 0;
        let constructors = self.state.constructor_mentions(&self.run, former.mention);
        for (constructor, built) in constructors.into_iter().zip(built) {
            if built == crate::rules::built::Built::Never {
                continue;
            }
            let before = self.state.region.refined();
            let scrutinee = self.state.region.local(type_);
            let fits =
                self.fit::<Refusal<R::Unknown>>(former, constructor, type_, scrutinee, environment);
            self.state.region.restore(before);
            fitting += u32::from(fits?.is_some());
        }
        Ok(fitting)
    }

    /// The constructor of a `type` that a value of a type is of, where it
    /// is told by the type alone: the one it has where it can be built,
    /// or the one of several that fits by the unification of its indices
    /// and can be built (rule 5 of Rules, `built.rs`). None for any other type. Nothing
    /// stays defined. O(the constructors), each one unification and the
    /// walk of its fields.
    ///
    /// # Errors
    ///
    /// The unknown the type, an index or a field waits on.
    pub fn alone(&mut self, type_: Value<R::Unknown>) -> Result<Option<u32>, Refusal<R::Unknown>> {
        let Value::Rigid(rigid) = self.weak_head(type_)? else {
            return Ok(None);
        };
        let former = self.state.region.rigids[rigid.0];
        if !matches!(
            self.state
                .declaration(&self.run, former.global(), Part::Kind),
            Some(Declaration::Former { .. })
        ) {
            return Ok(None);
        }
        let constructors = self.state.constructor_mentions(&self.run, former.mention);
        if let [constructor] = constructors[..] {
            let built = self.constructor_built(former, 0, constructor)?;
            return Ok((built != crate::rules::built::Built::Never).then_some(0));
        }
        let mut alone = None;
        for (number, constructor) in constructors.into_iter().enumerate() {
            let number = number as u32;
            if self.constructor_built(former, number, constructor)?
                == crate::rules::built::Built::Never
            {
                continue;
            }
            let before = self.state.region.refined();
            let scrutinee = self.state.region.local(type_);
            let fits = self.fit::<Refusal<R::Unknown>>(
                former,
                constructor,
                type_,
                scrutinee,
                Environment::EMPTY,
            );
            self.state.region.restore(before);
            if fits?.is_some() {
                if alone.is_some() {
                    return Ok(None);
                }
                alone = Some(number);
            }
        }
        Ok(alone)
    }

    /// Whether the constructors of a `type` are told apart by a tag: its
    /// indices leave several at some instance (`needs_tag`). One laid out
    /// alone has none either, and a `match` on it has one constructor that
    /// fits and can be built (`fitting`).
    pub(crate) fn tagged(&mut self, type_: Value<R::Unknown>) -> Result<bool, Refusal<R::Unknown>> {
        let Value::Rigid(rigid) = self.weak_head(type_)? else {
            return Ok(false);
        };
        let former = self.state.region.rigids[rigid.0];
        self.needs_tag(former.global())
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
    pub fn reads_motive(&mut self, type_: Value<R::Unknown>) -> Result<bool, Refusal<R::Unknown>> {
        let Value::Rigid(rigid) = self.weak_head(type_)? else {
            return Ok(self.is_proposition(type_)?);
        };
        let former = self.state.region.rigids[rigid.0];
        Ok(self.motive_matters(former, type_)?.is_some())
    }

    /// Whether a constructor fits the type of a scrutinee. None where it
    /// does not; otherwise what its branch is checked with, the variables
    /// defined being in force.
    pub(crate) fn fit<E: From<Refusal<R::Unknown>>>(
        &mut self,
        former: RigidNode,
        constructor: Mention,
        scrutinee_type: Value<R::Unknown>,
        scrutinee: Value<R::Unknown>,
        environment: Environment,
    ) -> Result<Option<Fitted<R::Unknown>>, E> {
        let before = self.state.region.refined();
        let constructed = self
            .constructed(former, constructor, environment)
            .map_err(refusal)?;
        let indices = self
            .index_equations(former, constructed.type_)
            .map_err(refusal)?;
        let mut defined = Vec::new();
        let Fit::Fits { mut left } =
            self.unify_indices(indices, |_, local, value| defined.push((local, value)))?
        else {
            return Ok(None);
        };
        // Where the indices are one, the constructor has the type of the
        // scrutinee, and the two are compared; where an equation of them
        // is left, the two are of two types.
        let typed = left.is_empty();
        if typed {
            let whole = vec![Equation {
                left: scrutinee,
                right: constructed.value,
                left_type: scrutinee_type,
                right_type: constructed.type_,
            }];
            match self.unify_indices(whole, |_, local, value| defined.push((local, value))) {
                Ok(Fit::Fits { left: of_value }) => left = of_value,
                Ok(Fit::Never) => {
                    self.state.region.restore(before);
                    return Ok(None);
                }
                Err(refusal) => {
                    self.state.region.restore(before);
                    return Err(refusal.into());
                }
            }
        }
        Ok(Some(Fitted {
            constructed,
            left,
            defined,
            typed,
        }))
    }

    /// The equations of the indices of a `type` applied, the type of a
    /// scrutinee, with those of the type a constructor gives: each at the
    /// type its index has under the indices before it, on its own side.
    fn index_equations(
        &mut self,
        former: RigidNode,
        constructed_type: Value<R::Unknown>,
    ) -> Result<Vec<Equation<R::Unknown>>, Wrong> {
        let parameters = self.state.parameters(&self.run, former.global())?;
        let given = former.arguments.unwrap_or(Arguments::NONE);
        if given.count == parameters {
            return Ok(Vec::new());
        }
        let Value::Rigid(other) = self.weak_head(constructed_type)? else {
            return Err(Wrong::ConstructorResult);
        };
        let other = self.state.region.rigids[other.0]
            .arguments
            .unwrap_or(Arguments::NONE);
        if other.count != given.count {
            return Err(Wrong::ConstructorResult);
        }
        let declared = self.state.declared_type(&self.run, former.mention)?;
        let Value::FunctionType(closure) = self.weak_head(declared)? else {
            return Err(Wrong::FormerType);
        };
        let (mut left_types, mut right_types) =
            (self.telescope_of(closure)?, self.telescope_of(closure)?);
        let mut equations = Vec::with_capacity((given.count - parameters) as usize);
        for position in 0..given.count {
            let left = self.state.region.value(given.start + position);
            let right = self.state.region.value(other.start + position);
            let (left, right) = (
                left.ok_or(Wrong::Malformed)?,
                right.ok_or(Wrong::Malformed)?,
            );
            if position >= parameters {
                equations.push(Equation {
                    left,
                    right,
                    left_type: self.parameter(&left_types)?,
                    right_type: self.parameter(&right_types)?,
                });
            }
            self.give(&mut left_types, left)?;
            self.give(&mut right_types, right)?;
        }
        Ok(equations)
    }

    /// Whether a `type` of the block in work needs a tag (`needs_tag`).
    ///
    /// # Errors
    ///
    /// What the unification of its indices refuses.
    pub fn own_needs_tag(
        &mut self,
        former: luminus_terms::Member,
    ) -> Result<bool, Refusal<R::Unknown>> {
        let root = self.state.root;
        let global = self
            .state
            .resolve(&self.run, root, luminus_terms::Target::Own(former));
        self.needs_tag(global)
    }

    /// Whether a `type` needs a tag: two of its constructors may meet
    /// (`language/proofs.md`, No size). A `type` with no index needs one
    /// where it has two constructors. With indices, the types two
    /// constructors give are unified with the parameters and the fields
    /// of both as variables, and an equation left counts as meeting.
    ///
    /// Time: O(1) with no index; otherwise one unification for each pair
    /// of constructors until a pair meets, so O(constructors squared)
    /// for a family whose constructors never meet. A table of the
    /// constructors by the head of their first index would ask only the
    /// pairs that share one. Kept for each former of a check.
    pub(crate) fn needs_tag(&mut self, former: Global) -> Result<bool, Refusal<R::Unknown>> {
        if self.state.constructors(&self.run, former).len() < 2 {
            return Ok(false);
        }
        let key = (former.source.0, former.member);
        if self.state.shortcuts.kept
            && let Some(known) = self.state.region.tags.get(&key)
        {
            return Ok(*known);
        }
        let mention = self.state.by_rule(former)?;
        let parameters = self.state.parameters(&self.run, former)?;
        let declared = self.state.declared_type(&self.run, mention)?;
        let indexed = match self.weak_head(declared)? {
            Value::FunctionType(closure) => {
                let mut telescope = self.telescope_of(closure)?;
                let indexed = telescope.count() > parameters;
                for _ in 0..parameters {
                    self.bind(&mut telescope)?;
                }
                indexed.then(|| self.given(&telescope))
            }
            _ => None,
        };
        let Some(arguments) = indexed else {
            self.state.region.tags.insert(key, true);
            return Ok(true);
        };
        let node = RigidNode {
            mention,
            arguments: Some(arguments),
        };
        let constructors = self.state.constructor_mentions(&self.run, mention);
        let mut meet = false;
        'pairs: for (number, &one) in constructors.iter().enumerate() {
            for &other in &constructors[number + 1..] {
                let before = self.state.region.refined();
                let one = self.constructed(node, one, crate::rules::value::Environment::EMPTY)?;
                let other =
                    self.constructed(node, other, crate::rules::value::Environment::EMPTY)?;
                let Value::Rigid(left) = self.weak_head(one.type_)? else {
                    return Err(Wrong::ConstructorResult.into());
                };
                let left = RigidNode {
                    arguments: self.state.region.rigids[left.0].arguments,
                    ..node
                };
                let equations = self.index_equations(left, other.type_)?;
                let fit = self.unify_indices(equations, |_, _, _| {})?;
                self.state.region.restore(before);
                if let Fit::Fits { .. } = fit {
                    meet = true;
                    break 'pairs;
                }
            }
        }
        self.state.region.tags.insert(key, meet);
        Ok(meet)
    }

    /// Whether a type is a `type` applied: one whose values have
    /// constructors to look at, and not a declared type.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a type no typed term has.
    pub fn has_constructors(&mut self, type_: Value<R::Unknown>) -> Result<bool, Wrong> {
        let Value::Rigid(former) = self.weak_head(type_)? else {
            return Ok(false);
        };
        let former = self.state.region.rigids[former.0];
        Ok(matches!(
            self.state
                .declaration(&self.run, former.global(), Part::Kind),
            Some(Declaration::Former { .. })
        ))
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
    pub fn constructors_split(&mut self, type_: Value<R::Unknown>) -> Result<Option<usize>, Wrong> {
        let Value::Rigid(former) = self.weak_head(type_)? else {
            return Ok(None);
        };
        let former = self.state.region.rigids[former.0];
        let Some(Declaration::Former { parameters, .. }) =
            self.state
                .declaration(&self.run, former.global(), Part::Kind)
        else {
            return Ok(None);
        };
        if self.is_known(former.global(), |known| {
            matches!(known, luminus_terms::Known::Quotient { .. })
        }) {
            return Ok(None);
        }
        let indexed = former.arguments.map_or(0, |given| given.count) != parameters;
        let count = self.state.constructors(&self.run, former.global()).len();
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
        type_: Value<R::Unknown>,
        number: u32,
    ) -> Result<Option<Telescope>, Wrong> {
        let Value::Rigid(former) = self.weak_head(type_)? else {
            return Ok(None);
        };
        let former = self.state.region.rigids[former.0];
        let Some(Declaration::Former { .. }) =
            self.state
                .declaration(&self.run, former.global(), Part::Kind)
        else {
            return Ok(None);
        };
        let Some(constructor) =
            self.state
                .constructor_mention(&self.run, former.mention, number as usize)
        else {
            return Ok(None);
        };
        Ok(self.fields_of(former, constructor)?.0)
    }

    /// The binders of a constructor of a `type` applied, the parameters
    /// of the type given: its fields are those left. None for a
    /// constructor with no binder.
    pub(crate) fn fields_of(
        &mut self,
        former: RigidNode,
        constructor: Mention,
    ) -> Result<(Option<Telescope>, Value<R::Unknown>), Wrong> {
        let parameters = self.state.parameters(&self.run, former.global())?;
        let given = former.arguments.unwrap_or(Arguments::NONE);
        if given.count < parameters {
            return Err(Wrong::FieldCount);
        }
        let declared = self.state.declared_type(&self.run, constructor)?;
        let telescope = match self.weak_head(declared)? {
            Value::FunctionType(closure) => {
                let mut telescope = self.telescope_of(closure)?;
                for position in 0..parameters {
                    let value = self.state.region.value(given.start + position);
                    self.give(&mut telescope, value.ok_or(Wrong::Malformed)?)
                        .map_err(|_| Wrong::FieldCount)?;
                }
                Some(telescope)
            }
            _ if parameters == 0 => None,
            _ => return Err(Wrong::FieldCount),
        };
        Ok((telescope, declared))
    }

    /// A constructor of the type of a scrutinee over new variables for
    /// its fields, inside an environment.
    pub(crate) fn constructed(
        &mut self,
        former: RigidNode,
        constructor: Mention,
        environment: Environment,
    ) -> Result<Constructed<R::Unknown>, Wrong> {
        let parameters = self.state.parameters(&self.run, former.global())?;
        let of_type = former.arguments.unwrap_or(Arguments::NONE);
        let (mut telescope, declared) = self.fields_of(former, constructor)?;
        let fields = telescope
            .as_ref()
            .map_or(0, |telescope| telescope.count() - parameters);
        let given = self.state.region.reserve((parameters + fields) as usize);
        let frame = self
            .state
            .region
            .frame_over(environment, given.start + parameters);
        let inside = Environment::of(environment, frame, fields);
        let mut bound = Vec::with_capacity(fields as usize);
        for position in 0..given.count {
            let value = if position < parameters {
                let value = self.state.region.value(of_type.start + position);
                value.ok_or(Wrong::Malformed)?
            } else {
                let Some(telescope) = &mut telescope else {
                    return Err(Wrong::Malformed);
                };
                let mark = self.next_binder(telescope)?.mark;
                let variable = self.bind(telescope)?;
                bound.push((variable, mark));
                variable
            };
            self.state.region.give(given.start + position, value);
        }
        let type_ = match &telescope {
            Some(telescope) => self.result(telescope)?,
            None => declared,
        };
        let value = self.state.region.rigid(RigidNode {
            mention: constructor,
            arguments: (given.count > 0).then_some(given),
        });
        Ok(Constructed {
            value,
            type_,
            inside,
            fields: bound,
        })
    }

    /// The refinement in force, the innermost: what the branches around
    /// what is checked now learned. A driver that leaves work for later
    /// keeps it, and stands under it again when it takes the work up
    /// (`refine_to`).
    #[must_use]
    pub fn refinement(&self) -> Option<Refinement<R::Unknown>> {
        self.state.region.refined()
    }

    /// Whether what was learned under a refinement still holds: it is
    /// among those in force, or is none. O(the refinements in force).
    #[must_use]
    pub fn in_force(&self, refinement: Option<Refinement<R::Unknown>>) -> bool {
        self.state.region.in_force(refinement)
    }

    /// Makes the refinements in force those a `refinement` named.
    pub fn refine_to(&mut self, to: Option<Refinement<R::Unknown>>) {
        self.state.region.restore(to);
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
        value: Value<R::Unknown>,
        since: Option<Refinement<R::Unknown>>,
    ) -> Result<bool, Refusal<R::Unknown>> {
        let refined = self.state.region.refined_under(since);
        if refined.is_empty() {
            return Ok(false);
        }
        let mut sought =
            |met: Met<R::Unknown>| matches!(met, Met::Local(local) if refined.contains(&local));
        let mut walk = Walk::new(&mut sought);
        match self.mentions(&mut walk, value, false)? {
            Mentions::No => Ok(false),
            Mentions::Waits(unknown) => Err(Refusal::Stuck(unknown)),
            Mentions::Somewhere | Mentions::UnderConstructors => Ok(true),
        }
    }

    /// The end of the sequence of a statement that took a value apart:
    /// its branch ends, and what its unification defined is in force no
    /// more. The answer is what its other branches hold that may not
    /// end, which is the sequence's, as what the branches of a `match`
    /// hold is the `match`'s: they give the value of the sequence.
    pub(crate) fn take_ends(
        &mut self,
        taking: Taking<R::Unknown>,
    ) -> Option<Box<crate::rules::holds::Holding>> {
        self.state.region.restore(taking.before);
        self.branch_ends();
        self.branches_end();
        let held = self.recursion.branch_held.split_off(taking.held_before);
        crate::rules::holds::Holding::joined(held)
    }
}

/// The constructors a rule asks in turn: those with a branch of their
/// own where there is a default branch, every one otherwise.
fn asked_in_turn(own: &[u32], default: bool, count: usize) -> Vec<u32> {
    if default {
        own.to_vec()
    } else {
        (0..count as u32).collect()
    }
}

/// Refuses unless the constructors with a branch of their own are in
/// order and of the type, and the one a statement takes, `but`, is of
/// the type and has none.
fn branches_stand(own: &[u32], but: Option<u32>, count: usize) -> Result<(), Wrong> {
    let out = |number: u32| number as usize >= count;
    if !own.is_sorted_by(|one, other| one < other)
        || own.last().is_some_and(|last| out(*last))
        || but.is_some_and(|but| out(but) || own.binary_search(&but).is_ok())
    {
        return Err(Wrong::BranchCount);
    }
    Ok(())
}

impl<'s, R: Run<'s>> Check<'s, R> {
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
        node: Over<'s, R>,
        scrutinee: Typed<R::Unknown>,
        subject: &Subject,
        own: Vec<u32>,
        default: bool,
    ) -> Rule<'s, AskingMotive<'s, R>, R> {
        let environment = self.run.writing().environment(node);
        self.take(&scrutinee)?;
        let scrutinee_type = scrutinee.type_();
        let scrutinee_term = self.here(&scrutinee);
        let scrutinee = self.value(&scrutinee)?;
        let (former, constructors) = self.taken_apart::<Refusal<R::Unknown>>(scrutinee_type)?;
        branches_stand(&own, None, constructors.len())?;
        let variable = self.state.region.local(scrutinee_type);
        let frame = self.state.region.frame(environment, 1);
        let start = self.state.region.frames[frame.0].start;
        self.state.region.give(start, variable);
        let inside = Environment::of(environment, frame, 1);
        self.names_its_value(subject)?;
        let taken = self.take_subject(
            subject,
            SubjectKind::Taken {
                type_: scrutinee_type,
                constructors: constructors.len() as u32,
                environment: Some(environment),
            },
        );
        // The motive, under one binder of the type of the scrutinee.
        let motive_variable = self.bind_local(node, Some(variable));
        self.run.writing().stand_in(node, inside);
        self.enter_type();
        let numbers = asked_in_turn(&own, default, constructors.len());
        let split = Split {
            node: Some(node),
            environment,
            scrutinee_type,
            scrutinee,
            scrutinee_term,
            taken,
            former,
            constructors,
            own,
            default,
            but: None,
            numbers,
            next: 0,
            written: Vec::new(),
            otherwise: None,
            fitting: 0,
            kind: (),
        };
        Ok(AskingMotive {
            split: Box::new(split),
            inside,
            variable,
            motive_variable,
        })
    }

    /// The rule of a statement that takes a value apart by the
    /// constructor of a number: each field is a name of the sequence from
    /// the next statement on, then each hypothesis, and what the
    /// unification defines stays in force to the end of the sequence.
    /// `own` and `default` say which other constructors have a branch, as
    /// for a `match`; such a branch gives the value of the sequence, of
    /// the type expected of it. The first step asks the type of the
    /// sequence the statement states, where nothing runs, which the type
    /// expected is to fit, as a `match` states its motive: what a
    /// sequence that stops at the statement is written back at
    /// (`quote.rs`). Then each other branch (`SplitStep`), then the rest
    /// of the sequence (`Rest`), which the driver gives back at its end
    /// (`take_ends`), the last taken first.
    ///
    /// # Errors
    ///
    /// `SequenceUnexpected` where no type is expected of the sequence,
    /// `NotAnInductive`, `RecordMatched`, `BranchCount`, and the unknown
    /// the type of the value waits on.
    pub fn take_statement(
        &mut self,
        sequence: &crate::rules::typing::Sequence<R::Unknown>,
        value: Typed<R::Unknown>,
        subject: Subject,
        constructor: u32,
        own: Vec<u32>,
        default: bool,
    ) -> Rule<'s, AskingStated<'s, R>, R> {
        // The other branches give the value of the sequence, which has a
        // type only where one is expected.
        let expected = sequence
            .expected()
            .ok_or(Wrong::SequenceUnexpected)?
            .type_();
        self.take(&value)?;
        let value_type = value.type_();
        let at = sequence.next_at();
        let value_term = self.statement_part(at, 0, &value)?;
        let value = self.value(&value)?;
        // The other branches stand where the statement does.
        let node = <R::Writing as Writing>::fresh().filter(|_| sequence.writes());
        let (former, constructors) = self.taken_apart::<Refusal<R::Unknown>>(value_type)?;
        branches_stand(&own, Some(constructor), constructors.len())?;
        let environment = sequence.inside();
        // The type of the sequence the statement states.
        self.enter_type();
        let numbers = asked_in_turn(&own, default, constructors.len());
        let split = Split {
            node,
            environment,
            scrutinee_type: value_type,
            scrutinee: value,
            scrutinee_term: value_term,
            taken: None,
            former,
            constructors,
            own,
            default,
            but: Some(constructor),
            numbers,
            next: 0,
            written: Vec::new(),
            otherwise: None,
            // The constructor taken fits.
            fitting: 1,
            kind: Stating {
                constructor,
                expected,
                at,
                subject,
            },
        };
        Ok(AskingStated {
            split: Box::new(split),
        })
    }

    /// The hypotheses of a default branch: for each constructor that has
    /// a branch of its own, and the one a statement takes, that the
    /// scrutinee is no value of it (`Stated::Excluded`); none where the
    /// type of the scrutinee lacks a parameter.
    fn exclusions(
        &mut self,
        former: RigidNode,
        constructors: &[Mention],
        numbers: &[u32],
        (scrutinee, scrutinee_type): (Value<R::Unknown>, Value<R::Unknown>),
    ) -> Result<Vec<Exclusion<R::Unknown>>, Wrong> {
        let parameters = self.state.parameters(&self.run, former.global())?;
        if numbers.is_empty() || former.arguments.map_or(0, |given| given.count) < parameters {
            return Ok(Vec::new());
        }
        numbers
            .iter()
            .map(|&number| {
                Ok(Exclusion {
                    former,
                    constructor: *constructors
                        .get(number as usize)
                        .ok_or(Wrong::BranchCount)?,
                    scrutinee,
                    scrutinee_type,
                })
            })
            .collect()
    }

    /// A hypothesis a branch binds, of the type it states, once the rule
    /// checked it: an erased variable.
    fn hypothesis_bound(&mut self, stated: Value<R::Unknown>) -> Value<R::Unknown> {
        let variable = self.state.region.local(stated);
        self.bound(variable, Some(Class::Ghost), None, 0);
        variable
    }
}

impl<'s, R: Run<'s>> AskingMotive<'s, R> {
    /// The environment the motive is under: that of the `match`, and the
    /// variable.
    #[must_use]
    pub fn inside(&self) -> Environment {
        self.inside
    }

    /// The variable of the type of the scrutinee the motive is under.
    #[must_use]
    pub fn variable(&self) -> Value<R::Unknown> {
        self.variable
    }

    /// The motive: the type expected of the `match`, whatever the
    /// scrutinee, or a family typed under the variable.
    ///
    /// # Errors
    ///
    /// `Misplaced`, `NotAType`, what is read of the motive, and what the
    /// first branch refuses.
    pub fn answer(
        self,
        check: &mut Check<'s, R>,
        motive: Motive<R::Unknown>,
    ) -> Rule<'s, SplitStep<'s, R, OfMatch<R::Unknown>>, R> {
        let Self {
            split,
            variable,
            motive_variable,
            ..
        } = self;
        let node = split.node.ok_or(Wrong::Malformed)?;
        if let Motive::Family(family) = &motive {
            check.take(family)?;
        }
        check.leave();
        check.run.writing().stand_in(node, split.environment);
        let motive_term = match &motive {
            Motive::Constant(expected) => match motive_variable {
                // Written under the motive's binder, which whoever runs
                // the rules has not in scope: its variable is named there.
                Some(_) => {
                    let naming: Vec<_> = match variable {
                        Value::Local(local) => check.state.region.locals[local.0]
                            .level
                            .map(|level| (local, level))
                            .into_iter()
                            .collect(),
                        _ => Vec::new(),
                    };
                    Some(R::written_back(
                        check,
                        expected.type_(),
                        Value::sort(None),
                        &naming,
                    )?)
                }
                None => None,
            },
            Motive::Family(family) => {
                check.is_sort(family.type_())?;
                Some(check.here(family))
            }
        };
        let motive_branch = match (motive_variable, motive_term) {
            (Some(variable), Some(body)) => Some(check.run.writing().write_branch(
                &[(variable, None)],
                &[],
                body,
            )),
            _ => None,
        };
        let kind = OfMatch {
            motive,
            motive_branch,
            owes: false,
            held_before: 0,
        };
        // What may be read out of a proof, and of a class of a quotient.
        let at_variable = kind.branch_type(check, split.environment, variable)?;
        let owes = check.match_reads(split.former, split.scrutinee_type, at_variable)?;
        check.branches_begin();
        // What the branches hold that may not end is the value's.
        let kind = OfMatch {
            owes,
            held_before: check.recursion.branch_held.len(),
            ..kind
        };
        (*split).with_kind(kind).next_branch(check)
    }
}

impl<'s, R: Run<'s>> AskingStated<'s, R> {
    /// The environment the type is stated in: before the statement.
    #[must_use]
    pub fn inside(&self) -> Environment {
        self.split.environment
    }

    /// The type expected of the sequence.
    #[must_use]
    pub fn expected(&self) -> Value<R::Unknown> {
        self.split.kind.expected
    }

    /// The type of the sequence the statement states, which the type
    /// expected is to fit.
    ///
    /// # Errors
    ///
    /// `Misplaced`, `NotAType`, `Mismatch`, and what comes after.
    pub fn answer(
        self,
        check: &mut Check<'s, R>,
        stated: Typed<R::Unknown>,
    ) -> Rule<'s, Next<'s, R, StatedWaits<'s, R>>, R> {
        let split = self.split;
        check.take(&stated)?;
        check.leave();
        check.is_sort(stated.type_())?;
        let stated_type = check.value(&stated)?;
        match check.fit_or_waits(split.kind.expected, stated_type)? {
            Compared::Holds => Ok(Next::Step((*split).stated_holds(check, stated)?)),
            Compared::Waits(blocked, comparison) => Ok(Next::Waits(Box::new(Waiting::new(
                StatedWaits { split, stated },
                blocked,
                comparison,
            )))),
        }
    }
}

impl<'s, R: Run<'s>> Split<'s, R, Stating<R::Unknown>> {
    /// The type a statement states fits the type expected: the statement
    /// takes its value apart, and its other branches are asked.
    fn stated_holds(
        self,
        check: &mut Check<'s, R>,
        stated: Typed<R::Unknown>,
    ) -> Rule<'s, SplitStep<'s, R, OfTake<R::Unknown>>, R> {
        let type_term = check.statement_part(self.kind.at, 0, &stated)?;
        // The rest of a block is no branch that could show it gives one
        // value for related values: a class is read by a `match`.
        if check.match_reads(self.former, self.scrutinee_type, self.kind.expected)? {
            return Err(Wrong::Fault(crate::rules::count::FaultKind::QuotientRead).into());
        }
        check.names_its_value(&self.kind.subject)?;
        let taken = check.take_subject(
            &self.kind.subject,
            SubjectKind::Taken {
                type_: self.scrutinee_type,
                constructors: self.constructors.len() as u32,
                environment: Some(self.environment),
            },
        );
        check.branches_begin();
        let kind = OfTake {
            constructor: self.kind.constructor,
            expected: self.kind.expected,
            type_term,
            held_before: check.recursion.branch_held.len(),
        };
        let mut split = self.with_kind(kind);
        split.taken = taken;
        split.next_branch(check)
    }
}

impl<'s, R: Run<'s>> GoesOn<'s, R> for StatedWaits<'s, R> {
    type Step = SplitStep<'s, R, OfTake<R::Unknown>>;

    fn go_on(self, check: &mut Check<'s, R>) -> Rule<'s, Self::Step, R> {
        (*self.split).stated_holds(check, self.stated)
    }
}

impl<'s, R: Run<'s>> crate::rules::undecided::sealed::Sealed for StatedWaits<'s, R> {}

impl<'s, R: Run<'s>, K> Split<'s, R, K> {
    /// The same split, for the rule as it stands now.
    fn with_kind<L>(self, kind: L) -> Box<Split<'s, R, L>> {
        let Split {
            node,
            environment,
            scrutinee_type,
            scrutinee,
            scrutinee_term,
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

impl<'s, R: Run<'s>, K: SplitKind<'s, R>> Split<'s, R, K> {
    /// The next branch: of the next constructor that fits and has one,
    /// then the default branch; once each is checked, what the rule ends
    /// with.
    fn next_branch(
        mut self: Box<Self>,
        check: &mut Check<'s, R>,
    ) -> Rule<'s, SplitStep<'s, R, K>, R> {
        while let Some(&number) = self.numbers.get(self.next) {
            self.next += 1;
            if Some(number) == self.but {
                continue;
            }
            let has_branch = self.own.binary_search(&number).is_ok();
            let constructor = *self
                .constructors
                .get(number as usize)
                .ok_or(Wrong::BranchCount)?;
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
    fn default_branch(
        mut self: Box<Self>,
        check: &mut Check<'s, R>,
    ) -> Rule<'s, SplitStep<'s, R, K>, R> {
        let mut excluded = self.own.clone();
        if let Some(but) = self.but {
            let at = excluded.partition_point(|&number| number < but);
            excluded.insert(at, but);
        }
        let others = self.constructors.len().saturating_sub(excluded.len());
        if others > 0 {
            check.branch_begins();
            check.default_begins(self.taken);
        } else {
            check.unreached_branch_begins();
        }
        self.fitting += others;
        let sides = (self.scrutinee, self.scrutinee_type);
        let exclusions = check.exclusions(self.former, &self.constructors, &excluded, sides)?;
        let entering = Entering {
            arm: Arm::Default,
            before: check.refinement(),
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
    fn hypotheses(
        self: Box<Self>,
        check: &mut Check<'s, R>,
        entering: Entering<R::Unknown>,
        says: Says<R::Unknown>,
    ) -> Rule<'s, SplitStep<'s, R, K>, R> {
        let says = match says {
            Says::Equations(equations) => Says::Equations(check.one_typed(&equations)?),
            exclusions @ Says::Exclusions(_) => exclusions,
        };
        if says.len() == 0 {
            return self.offers(check, entering);
        }
        let offset = entering.fields.len() as u32;
        let frame = check
            .state
            .region
            .frame(self.environment, offset as usize + says.len());
        let start = check.state.region.frames[frame.0].start;
        for (field, variable) in entering.fields.iter().enumerate() {
            check.state.region.give(start + field as u32, *variable);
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
        check: &mut Check<'s, R>,
        binding: Box<Binding<R::Unknown>>,
    ) -> Rule<'s, SplitStep<'s, R, K>, R> {
        check.enter_type();
        Ok(SplitStep::AsksHypothesis(AskingHypothesis {
            split: self,
            binding,
        }))
    }

    /// Asks a branch, its fields and its hypotheses bound: a rule that
    /// writes opens a binder for each and writes the branch the driver
    /// answers, which stands in the environment of the branch. The
    /// default branch of a statement is written where the statement
    /// stands, as a `match`'s.
    fn offers(
        self: Box<Self>,
        check: &mut Check<'s, R>,
        entering: Entering<R::Unknown>,
    ) -> Rule<'s, SplitStep<'s, R, K>, R> {
        let expected = self
            .kind
            .branch_type(check, self.environment, entering.at)?;
        let expected = check.expected(expected);
        let default = entering.arm == Arm::Default;
        let given_back = (default && <R::Writing as Writing>::WRITES)
            .then(|| check.given_back(self.scrutinee_term, self.scrutinee_type, self.environment));
        let node = match self.node {
            Some(node) => Some(node),
            None if default => Some(<Check<'s, R>>::read_node(
                self.scrutinee_term,
                self.environment,
            )),
            None => None,
        };
        let opened = match node {
            Some(node) => {
                let opened = check.open_branch::<Refusal<R::Unknown>>(
                    node,
                    &entering.fields,
                    &entering.hypotheses,
                )?;
                check.run.writing().stand_in(node, entering.inside);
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
        Ok(SplitStep::AsksBranch(AskingBranch {
            split: self,
            offered: Box::new(offered),
        }))
    }
}

impl<'s, R: Run<'s>, K: SplitKind<'s, R>> AskingHypothesis<'s, R, K> {
    /// The hypothesis asked.
    #[must_use]
    pub fn hypothesis(&self) -> Hypothesis<'_, R::Unknown> {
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

    /// The type the branch states for the hypothesis, none where it
    /// states none: the known `Equal` of its equation, or that the
    /// scrutinee is no value of the constructor it excludes. A default
    /// branch states all of them or none.
    ///
    /// # Errors
    ///
    /// `FieldCount` where the branch states none, `HypothesisType` where
    /// it states another, and what comes after.
    pub fn answer(
        self,
        check: &mut Check<'s, R>,
        stated: Option<Value<R::Unknown>>,
    ) -> Rule<'s, SplitStep<'s, R, K>, R> {
        let Self { split, mut binding } = self;
        check.leave();
        let position = binding.entering.hypotheses.len();
        let stated = match (&binding.says, stated) {
            (Says::Equations(equations), stated) => {
                let stated = stated.ok_or(Wrong::FieldCount)?;
                let equation = equations.get(position).ok_or(Wrong::Malformed)?;
                check.states_equation(stated, equation)?;
                stated
            }
            (Says::Exclusions(exclusions), Some(stated)) => {
                let exclusion = exclusions.get(position).ok_or(Wrong::Malformed)?;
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
        let start = check.state.region.frames[binding.frame.0].start;
        let at = binding.offset + position as u32;
        check.state.region.give(start + at, variable);
        binding.entering.hypotheses.push(variable);
        if binding.entering.hypotheses.len() < binding.says.len() {
            return split.asks_hypothesis(check, binding);
        }
        let mut entering = binding.entering;
        entering.inside = Environment::of(split.environment, binding.frame, at + 1);
        split.offers(check, entering)
    }
}

impl<'s, R: Run<'s>, K: SplitKind<'s, R>> AskingBranch<'s, R, K> {
    /// The branch asked: the driver walks it under the refinement of its
    /// constructor, in force until the next step. The scrutinee given
    /// back to the default branch is in the first offer alone.
    pub fn offer(&mut self) -> Offer<'_, R::Unknown> {
        let offered = &mut *self.offered;
        Offer {
            arm: offered.entering.arm,
            inside: offered.entering.inside,
            fields: &offered.entering.fields,
            hypotheses: &offered.entering.hypotheses,
            expected: offered.expected,
            dead: offered.entering.dead,
            given_back: offered.given_back.take(),
        }
    }

    /// The branch: the names of its fields, and its body, of the type the
    /// branch has. The refinement of the branch ends here.
    ///
    /// # Errors
    ///
    /// `Misplaced`, `Mismatch`, and what comes after.
    pub fn answer(
        self,
        check: &mut Check<'s, R>,
        answered: BranchPart<R::Unknown>,
    ) -> Rule<'s, SplitStep<'s, R, K>, R> {
        let found = answered.body.type_();
        let expected = self.offered.expected.type_();
        if found != expected {
            let compared = check.has_type_or_waits(found, expected, |check| {
                check.value(&answered.body).map_err(Refusal::from)
            })?;
            if let Compared::Waits(blocked, comparison) = compared {
                let waits = BranchWaits {
                    asking: self,
                    answered,
                };
                return Ok(SplitStep::Waits(Box::new(Waiting::new(
                    waits, blocked, comparison,
                ))));
            }
        }
        self.taken(check, answered)
    }

    /// The branch, once its type is the one it has: taken, written, and
    /// its refinement ended.
    fn taken(
        self,
        check: &mut Check<'s, R>,
        mut answered: BranchPart<R::Unknown>,
    ) -> Rule<'s, SplitStep<'s, R, K>, R> {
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
        check.recursion.branch_held.extend(held.map(|held| *held));
        check.value_ends_path(expected.type_());
        let written = match node {
            Some(node) => {
                check.run.writing().stand_in(node, split.environment);
                check.close_branch(opened, &answered.names, &answered.body)
            }
            None => None,
        };
        check.refine_to(entering.before);
        check.branch_ends();
        match (entering.arm, written) {
            (Arm::Constructor(number), Some(branch)) => split.written.push((number, branch)),
            (Arm::Default, written) => split.otherwise = written,
            _ => {}
        }
        split.next_branch(check)
    }
}

impl<'s, R: Run<'s>, K: SplitKind<'s, R>> GoesOn<'s, R> for BranchWaits<'s, R, K> {
    type Step = SplitStep<'s, R, K>;

    fn go_on(self, check: &mut Check<'s, R>) -> Rule<'s, Self::Step, R> {
        self.asking.taken(check, self.answered)
    }
}

impl<'s, R: Run<'s>, K> crate::rules::undecided::sealed::Sealed for BranchWaits<'s, R, K> {}

impl<U> crate::rules::undecided::sealed::Sealed for OfMatch<U> {}

impl<'s, R: Run<'s>> SplitKind<'s, R> for OfMatch<R::Unknown> {
    type Ends = MatchEnds<'s, R>;

    fn branch_type(
        &self,
        check: &mut Check<'s, R>,
        environment: Environment,
        at: Value<R::Unknown>,
    ) -> Rule<'s, Value<R::Unknown>, R> {
        match &self.motive {
            Motive::Constant(expected) => Ok(expected.type_()),
            Motive::Family(family) => Ok(check.under(family.term(), environment, at)?),
        }
    }

    fn ends(
        split: Box<Split<'s, R, Self>>,
        check: &mut Check<'s, R>,
    ) -> Rule<'s, MatchEnds<'s, R>, R> {
        check.branches_end();
        check.subject_fits(split.taken, split.fitting as u32);
        if split.kind.owes {
            return Respecting::begin(split, check);
        }
        Ok(MatchEnds::Typed((*split).typed_match(check, None)?))
    }
}

impl<'s, R: Run<'s>> Split<'s, R, OfMatch<R::Unknown>> {
    /// The `match` typed, of the motive at the scrutinee, its node
    /// written with what a class of a quotient owes.
    fn typed_match(
        self,
        check: &mut Check<'s, R>,
        respecting: Option<Branch>,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let type_ = self
            .kind
            .branch_type(check, self.environment, self.scrutinee)?;
        let held = check.recursion.branch_held.split_off(self.kind.held_before);
        let holding = crate::rules::holds::Holding::joined(held);
        let node = self.node.ok_or(Wrong::Malformed)?;
        let Split {
            scrutinee_term,
            written,
            otherwise,
            kind: OfMatch { motive_branch, .. },
            ..
        } = self;
        Ok(
            check.typed(node, type_, holding, |builder| match motive_branch {
                Some(motive) => builder.match_respecting(
                    scrutinee_term,
                    motive,
                    &written,
                    otherwise,
                    respecting,
                ),
                None => scrutinee_term,
            }),
        )
    }
}

impl<'s, R: Run<'s>> Respecting<'s, R> {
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
    fn begin(
        split: Box<Split<'s, R, OfMatch<R::Unknown>>>,
        check: &mut Check<'s, R>,
    ) -> Rule<'s, MatchEnds<'s, R>, R> {
        let class = *split.constructors.first().ok_or(Wrong::Malformed)?;
        let first = split.written.first().map(|(_, branch)| *branch);
        let given = split.former.arguments.unwrap_or(Arguments::NONE);
        let argument = |check: &Check<'s, R>, position| {
            check
                .state
                .region
                .value(given.start + position)
                .ok_or(Wrong::Malformed)
        };
        let of = argument(check, 0)?;
        let related = argument(check, 1)?;
        let parameters: Vec<_> = (0..given.count)
            .map(|position| argument(check, position))
            .collect::<Result<_, _>>()?;
        let (one, other) = (check.state.region.local(of), check.state.region.local(of));
        let pair = check.values(&[one, other]);
        let related = check.state.applied(&check.run, related, pair)?;
        let proof = check.state.region.local(related);
        let names = [one, other, proof];
        let frame = check.state.region.frame(split.environment, 3);
        let start = check.state.region.frames[frame.0].start;
        for (position, name) in names.iter().enumerate() {
            check.state.region.give(start + position as u32, *name);
        }
        let inside = Environment::of(split.environment, frame, 3);
        check.enter_type();
        for name in names {
            check.bound(name, Some(Class::Ghost), None, 0);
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
    fn next_side(mut self: Box<Self>, check: &mut Check<'s, R>) -> Rule<'s, MatchEnds<'s, R>, R> {
        while self.sides.len() < 2 {
            let value = self.names[self.sides.len()];
            let mut arguments = self.parameters.clone();
            arguments.push(value);
            let arguments = check.values(&arguments);
            let at_class = check.state.region.rigid(RigidNode {
                mention: self.class,
                arguments: Some(arguments),
            });
            let type_ = self
                .split
                .kind
                .branch_type(check, self.split.environment, at_class)?;
            let Some(written) = self.first else {
                return Ok(MatchEnds::AsksBranchAt(AskingBranchAt {
                    respecting: self,
                    value,
                    type_,
                }));
            };
            let branch = check.branch_at(written, self.split.environment, &[value])?;
            self.sides.push((type_, branch));
        }
        let [(from, left), (to, right)] = [self.sides[0], self.sides[1]];
        let equation = Equation {
            left: check.cast_value(from, to, left),
            right,
            left_type: to,
            right_type: to,
        };
        let node = self.split.node.ok_or(Wrong::Malformed)?;
        let opened = check.open_branch::<Refusal<R::Unknown>>(node, &self.names, &[])?;
        check.run.writing().stand_in(node, self.inside);
        Ok(MatchEnds::AsksRespects(AskingRespects {
            respecting: self,
            equation,
            opened,
        }))
    }
}

impl<'s, R: Run<'s>> AskingBranchAt<'s, R> {
    /// The value the branch is asked at, for its field.
    #[must_use]
    pub fn field(&self) -> Value<R::Unknown> {
        self.value
    }

    /// The environment of the `match`.
    #[must_use]
    pub fn environment(&self) -> Environment {
        self.respecting.split.environment
    }

    /// The value of the branch at the value asked.
    ///
    /// # Errors
    ///
    /// What comes after.
    pub fn answer(
        self,
        check: &mut Check<'s, R>,
        branch: Value<R::Unknown>,
    ) -> Rule<'s, MatchEnds<'s, R>, R> {
        let mut respecting = self.respecting;
        respecting.sides.push((self.type_, branch));
        respecting.next_side(check)
    }
}

impl<'s, R: Run<'s>> AskingRespects<'s, R> {
    /// The environment the proof is under: the two values and the proof
    /// that they are related.
    #[must_use]
    pub fn inside(&self) -> Environment {
        self.respecting.inside
    }

    /// The two values and the proof that they are related.
    #[must_use]
    pub fn names(&self) -> [Value<R::Unknown>; 3] {
        self.respecting.names
    }

    /// What the proof is to be the `Equal` of.
    #[must_use]
    pub fn equation(&self) -> &Equation<R::Unknown> {
        &self.equation
    }

    /// The proof, typed under the three names.
    ///
    /// # Errors
    ///
    /// `Misplaced`, `HypothesisType` where it proves another equation,
    /// and the unknown its type waits on.
    pub fn answer(
        self,
        check: &mut Check<'s, R>,
        proof: Typed<R::Unknown>,
    ) -> Rule<'s, MatchEnds<'s, R>, R> {
        let Self {
            respecting,
            equation,
            opened,
        } = self;
        let split = respecting.split;
        let node = split.node.ok_or(Wrong::Malformed)?;
        check.run.writing().stand_in(node, split.environment);
        check.take(&proof)?;
        check.states_equation(proof.type_(), &equation)?;
        let written = check.close_branch(opened, &[], &proof);
        check.leave();
        Ok(MatchEnds::Typed((*split).typed_match(check, written)?))
    }
}

impl<U> crate::rules::undecided::sealed::Sealed for OfTake<U> {}

impl<'s, R: Run<'s>> SplitKind<'s, R> for OfTake<R::Unknown> {
    type Ends = Rest<'s, R>;

    fn branch_type(
        &self,
        _: &mut Check<'s, R>,
        _: Environment,
        _: Value<R::Unknown>,
    ) -> Rule<'s, Value<R::Unknown>, R> {
        Ok(self.expected)
    }

    fn ends(split: Box<Split<'s, R, Self>>, _: &mut Check<'s, R>) -> Rule<'s, Rest<'s, R>, R> {
        Ok(Rest { split })
    }
}

impl<'s, R: Run<'s>> Rest<'s, R> {
    /// The rest of the sequence is the branch of the constructor taken:
    /// what its unification defines is in force, and its fields are the
    /// next names of the sequence, each named as `names` says, then each
    /// hypothesis, asked in turn.
    ///
    /// # Errors
    ///
    /// `NeverFits` where the constructor does not fit the type of the
    /// value, and the unknown its indices wait on.
    pub fn bind(
        self,
        check: &mut Check<'s, R>,
        sequence: &mut crate::rules::typing::Sequence<R::Unknown>,
        names: Vec<Option<Name>>,
    ) -> Rule<'s, RestStep<'s, R>, R> {
        let split = self.split;
        let before = check.refinement();
        let constructor = split.kind.constructor;
        let mention = *split
            .constructors
            .get(constructor as usize)
            .ok_or(Wrong::BranchCount)?;
        let fitted = check.fit::<Refusal<R::Unknown>>(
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
            ..
        }) = fitted
        else {
            return Err(Wrong::NeverFits.into());
        };
        check.subject_fits(split.taken, split.fitting as u32);
        check.branch_begins();
        for (local, value) in defined {
            check.refined(local, value);
        }
        // How many names the statement binds is known here and not
        // before: its fields, and one for each equation left.
        let equations = check.one_typed(&left)?;
        let fields = constructed.fields.len();
        check.room(sequence, fields + equations.len());
        let mut bound = Vec::with_capacity(fields + equations.len());
        for (field, (variable, mark)) in constructed.fields.iter().enumerate() {
            check.give_value(sequence.names_mut(), *variable)?;
            check.bound_out_of(
                *variable,
                *mark,
                (split.taken, field as u32),
                split.scrutinee,
            );
            bound.push(*variable);
        }
        let binding = BindingRest {
            split,
            before,
            fields,
            bound,
            equations,
            names,
        };
        Box::new(binding).next(check, sequence)
    }
}

impl<'s, R: Run<'s>> BindingRest<'s, R> {
    /// The next hypothesis, asked; once each is bound, the statement is
    /// written, a binder for each name and the type of each hypothesis
    /// under the names before it.
    fn next(
        self: Box<Self>,
        check: &mut Check<'s, R>,
        sequence: &mut crate::rules::typing::Sequence<R::Unknown>,
    ) -> Rule<'s, RestStep<'s, R>, R> {
        if self.bound.len() < self.fields + self.equations.len() {
            check.enter_type();
            let inside = sequence.inside();
            return Ok(RestStep::AsksHypothesis(AskingRest {
                taking: self,
                inside,
            }));
        }
        let Self {
            split,
            before,
            fields,
            bound,
            names,
            ..
        } = *self;
        let held_before = split.kind.held_before;
        if <R::Writing as Writing>::WRITES && sequence.writes() {
            let mut types = Vec::with_capacity(bound.len() - fields);
            let mut naming = Vec::with_capacity(bound.len());
            for (position, variable) in bound.iter().enumerate() {
                if position >= fields {
                    let Value::Local(local) = *variable else {
                        return Err(Wrong::Malformed.into());
                    };
                    let type_ = check.state.region.locals[local.0].type_;
                    types.push(R::written_back(check, type_, Value::sort(None), &naming)?);
                }
                check.named_in(sequence, names.get(position).copied().flatten());
                if let Value::Local(local) = *variable {
                    naming.push((local, check.run.writing().depth() - 1));
                }
            }
            let Split {
                scrutinee_term,
                written,
                otherwise,
                kind:
                    OfTake {
                        constructor,
                        type_term,
                        ..
                    },
                ..
            } = *split;
            sequence.push_written(luminus_terms::Bound::Take {
                value: scrutinee_term,
                type_: type_term,
                constructor,
                count: bound.len() as u32,
                hypotheses: types,
                others: written,
                default: otherwise,
            });
        }
        sequence
            .opened
            .push(crate::rules::typing::Opened::Taking(Taking {
                before,
                held_before,
            }));
        Ok(RestStep::Bound(bound))
    }
}

impl<'s, R: Run<'s>> AskingRest<'s, R> {
    /// The hypothesis asked.
    #[must_use]
    pub fn hypothesis(&self) -> Hypothesis<'_, R::Unknown> {
        let position = self.taking.bound.len() - self.taking.fields;
        Hypothesis {
            arm: Arm::Constructor(self.taking.split.kind.constructor),
            position,
            stated: Stated::Equation(&self.taking.equations[position]),
            inside: self.inside,
        }
    }

    /// The type the statement states for the hypothesis.
    ///
    /// # Errors
    ///
    /// `FieldCount` where it states none, `HypothesisType` where it
    /// states another, and what comes after.
    pub fn answer(
        self,
        check: &mut Check<'s, R>,
        sequence: &mut crate::rules::typing::Sequence<R::Unknown>,
        stated: Option<Value<R::Unknown>>,
    ) -> Rule<'s, RestStep<'s, R>, R> {
        let mut taking = self.taking;
        check.leave();
        let position = taking.bound.len() - taking.fields;
        let equation = *taking.equations.get(position).ok_or(Wrong::Malformed)?;
        let stated = stated.ok_or(Wrong::FieldCount)?;
        check.states_equation(stated, &equation)?;
        let variable = check.hypothesis_bound(stated);
        check.give_value(sequence.names_mut(), variable)?;
        taking.bound.push(variable);
        taking.next(check, sequence)
    }
}

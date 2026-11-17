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
//! Time: one unification for each constructor that has a branch, and for
//! each constructor where there is no default; beside it O(the fields)
//! for a branch. Space: the fields of each branch.

use luminus_terms::{
    Branch, Class, Declaration, Form, Known, Name, Read, SequenceStatement, StatementCursor, Tag,
    Term, Variable,
};

use crate::rules::asked::Asked;
use crate::rules::check::Check;
use crate::rules::count::{Subject, SubjectKind};
use crate::rules::evaluate::{Arm, Control};
use crate::rules::extension::{Extension, Rule, Table};
use crate::rules::mentions::{Mentions, Met, Walk};
use crate::rules::run::{Conversion, Part, Refusal, Run, Wrong};
use crate::rules::typed::{Expected, Over, Typed, Writing};
use crate::rules::typing::Telescope;
use crate::rules::unify::{Equation, Fit};
use crate::rules::value::{
    Arguments, ClosureNode, Elimination, EliminationKind, Environment, Global, Mention, Refinement,
    RigidNode, Value,
};

/// Whether the constructors of each former asked meet, kept for a
/// check (`needs_tag`). The region holds it and forgets it with the
/// check; what is inside is this module's alone, so only `needs_tag`
/// reads or writes an answer.
#[derive(Default)]
pub(crate) struct Tags(luminus_structures::Map<(u32, luminus_terms::Member), bool>);

impl Tags {
    /// Forgets every answer.
    pub(crate) fn forget(&mut self) {
        self.0.clear();
    }
}

/// The rules of a `match`.
pub struct Matches;

impl<'s, R: Run<'s>> Extension<'s, R> for Matches {
    // The scrutinee is entered with the `match` waiting for its value.
    const RULES: Table<'s, R> = Table::<'s, R>::of("matches")
        .spine(
            crate::rules::value::EliminationKind::Match,
            "two matches that wait on one value",
            true,
            Check::same_matched,
        )
        // A class of a quotient is no record: only a `match` reads its
        // value.
        .fields_of_known(
            luminus_terms::KnownKind::Quotient,
            "a class of a quotient has no fields",
            |_, _| Ok(None),
        )
        .fields(
            crate::rules::convert::Compared::Rigid,
            "the fields of a `type` of one constructor",
            Check::record_of_former,
        )
        .sees(
            crate::rules::value::ValueKind::Rigid,
            crate::rules::value::ValueKind::Rigid,
            "a value of a `type` seen at the `type` at other arguments",
            |check, from, to, value| {
                let (Value::Rigid(left), Value::Rigid(right)) = (from, to) else {
                    return Err(Wrong::Malformed);
                };
                let (left, right) = (
                    check.state.region.rigids[left.0],
                    check.state.region.rigids[right.0],
                );
                check.cast_constructor(left, right, (from, to), value)
            },
        )
        .evaluates(Tag::Match, "a match", |state, run, closure| {
            let Form::Match { scrutinee, .. } = state.form_at(run, closure) else {
                return Err(Wrong::Malformed);
            };
            Ok(Control::EnterScrutinee(
                ClosureNode {
                    term: scrutinee,
                    ..closure
                },
                closure,
            ))
        })
        .eliminates(
            EliminationKind::Match,
            "a match given its scrutinee",
            |state, run, value, elimination| {
                let Elimination::Match(made) = elimination else {
                    return Err(Wrong::Malformed);
                };
                let closure = state.region.closures[made.0];
                state.scrutinize(run, value, closure, Some(made))
            },
        )
        .types(Tag::Match, "a match", Check::infer_match);
}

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

/// What the rule of a `match` on a class of a quotient asks its driver,
/// where the type of the `match` is no proposition
/// (`language/syntax.md`, A `match` on a quotient).
#[derive(Debug)]
pub enum Respects<'a, U> {
    /// The value of the branch of the class at a value for its field,
    /// in the environment of the `match`.
    Branch {
        field: Value<U>,
        environment: Environment,
    },
    /// The type of the proof that the branch gives one value for related
    /// values. It stands under three names, two values and the proof that
    /// they are related, and it is to be the `Equal` of `equation`: the
    /// branch at the first, cast to the type of the `match` at the class
    /// of the second, and the branch at the second.
    Proof {
        inside: Environment,
        names: [Value<U>; 3],
        equation: &'a Equation<U>,
    },
}

/// The environment of a branch with its hypotheses, and the hypotheses.
type WithHypotheses<U> = (Environment, Vec<Value<U>>);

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

/// What a driver answers for what the rule of a `match` on a class of a
/// quotient asks: the branch at a value, or the proof, typed under the
/// three names the rule gave.
#[derive(Debug)]
pub enum RespectsPart<U> {
    Branch(Value<U>),
    Proof(Typed<U>),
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

/// What a default branch excludes: the constructors that have a branch
/// of their own, by number, of the former the scrutinee is of.
struct Excluded<'a, U> {
    former: RigidNode,
    constructors: &'a [Mention],
    numbers: &'a [u32],
    scrutinee: Value<U>,
    scrutinee_type: Value<U>,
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
/// (`Check::take_ends`).
#[derive(Debug)]
#[must_use]
pub struct Taking<U> {
    before: Option<Refinement<U>>,
}

/// A constructor of a split whose branch a rule is about to offer.
struct Entered<U> {
    /// The refinements in force before the constructor was tried.
    before: Option<Refinement<U>>,
    inside: Environment,
    fields: Vec<Value<U>>,
    hypotheses: Vec<Value<U>>,
    /// The value the motive is read at: the constructor where it is
    /// known to have the type of the scrutinee, else the scrutinee.
    at: Value<U>,
    dead: bool,
}

/// What a rule does with a constructor of a split.
enum Entry<U> {
    /// It does not fit and has no branch.
    Omitted,
    /// It fits and has no branch.
    Missing,
    Branch(Entered<U>),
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

fn refusal<U, E: From<Refusal<U>>>(wrong: Wrong) -> E {
    Refusal::Wrong(wrong).into()
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// The rule of a `match`. The type of the scrutinee is a `type` that
    /// is no record. `own` holds the numbers of the constructors that
    /// have a branch, in order, and `default` says there is a branch for
    /// the others. The motive is a type under a variable of the type of
    /// the scrutinee, and the `match` has the motive at the scrutinee.
    /// `motive_sort` is given the environment with the variable and the
    /// variable, and answers the type of the motive; `motive` answers the
    /// motive at a value; `hypothesis` answers the type a branch states
    /// for one of its hypotheses; `branch` checks a branch offered;
    /// `missing` answers the error for a constructor that fits and has no
    /// branch; `respects` answers what a `match` on a class of a quotient
    /// is asked where its type is no proposition.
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
    /// `NotAnInductive`, `RecordMatched`, `BranchCount`, `NotAType`, what
    /// `missing` answers, the unknown a type or an index waits on, and
    /// what the parts refuse.
    #[expect(clippy::too_many_arguments, reason = "a `match` has that many parts")]
    pub fn eliminate<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        scrutinee: Typed<R::Unknown>,
        subject: &Subject,
        own: &[u32],
        default: bool,
        motive: impl FnOnce(&mut Self, Environment, Value<R::Unknown>) -> Result<Motive<R::Unknown>, E>
        + Send,
        mut hypothesis: impl FnMut(
            &mut Self,
            Hypothesis<'_, R::Unknown>,
        ) -> Result<Option<Value<R::Unknown>>, E>,
        mut branch: impl FnMut(&mut Self, Offer<'_, R::Unknown>) -> Result<BranchPart<R::Unknown>, E>
        + Send,
        mut missing: impl FnMut(&mut Self, u32) -> E,
        respects: impl FnMut(&mut Self, Respects<'_, R::Unknown>) -> Result<RespectsPart<R::Unknown>, E>
        + Send,
    ) -> Result<Typed<R::Unknown>, E> {
        let environment = self.run.writing().environment(node);
        self.take(&scrutinee).map_err(refusal)?;
        let scrutinee_type = scrutinee.type_();
        let scrutinee_term = self.here(&scrutinee);
        let scrutinee = self.value(&scrutinee).map_err(refusal)?;
        let (former, constructors) = self.taken_apart(scrutinee_type)?;
        if !own.is_sorted_by(|one, other| one < other)
            || own
                .last()
                .is_some_and(|last| *last as usize >= constructors.len())
        {
            return Err(refusal(Wrong::BranchCount));
        }

        let variable = self.state.region.local(scrutinee_type);
        let frame = self.state.region.frame(environment, 1);
        let start = self.state.region.frames[frame.0].start;
        self.state.region.give(start, variable);
        let with_variable = Environment::of(environment, frame, 1);
        self.names_its_value(subject).map_err(refusal)?;
        let taken = self.take_subject(
            subject,
            SubjectKind::Taken {
                type_: scrutinee_type,
                constructors: constructors.len() as u32,
                environment: Some(environment),
            },
        );
        // The motive, under one binder of the type of the scrutinee.
        let motive_variable = self.run.writing().bind(node);
        self.run.writing().stand_in(node, with_variable);
        self.enter_type();
        let answered = motive(self, with_variable, variable).and_then(|answered| {
            if let Motive::Family(family) = &answered {
                self.take(family).map_err(refusal)?;
            }
            Ok(answered)
        });
        self.leave();
        self.run.writing().stand_in(node, environment);
        let answered = answered?;
        let motive_term = match &answered {
            Motive::Constant(expected) => match motive_variable {
                Some(_) => Some(
                    R::written_back(self, expected.type_(), Value::sort(None), &[])
                        .map_err(E::from)?,
                ),
                None => None,
            },
            Motive::Family(family) => {
                self.is_sort(family.type_())?;
                Some(self.here(family))
            }
        };
        let motive_branch = match (motive_variable, motive_term) {
            (Some(variable), Some(body)) => Some(self.run.writing().write_branch(
                &[(variable, None)],
                &[],
                body,
            )),
            _ => None,
        };
        let mut motive = |check: &mut Self, value: Value<R::Unknown>| match &answered {
            Motive::Constant(expected) => Ok::<_, E>(expected.type_()),
            Motive::Family(family) => Ok(check
                .under(family.term(), environment, value)
                .map_err(refusal)?),
        };
        // What may be read out of a proof, and of a class of a quotient.
        let at_variable = motive(self, variable)?;
        let owes = self.match_reads(former, scrutinee_type, at_variable)?;

        let mut written = Vec::new();
        let mut otherwise = None;
        self.branches_begin();
        // What the branches hold that may not end is the value's.
        let held_before = self.recursion.branch_held.len();
        let mut fitting = 0;
        let numbers: Vec<u32> = if default {
            own.to_vec()
        } else {
            (0..constructors.len() as u32).collect()
        };
        for number in numbers {
            let has_branch = own.binary_search(&number).is_ok();
            let global = constructors[number as usize];
            let subject = (scrutinee_type, scrutinee, taken);
            let entered = match self.enter_constructor(
                former,
                (global, number),
                has_branch,
                subject,
                environment,
                &mut hypothesis,
            )? {
                Entry::Omitted => continue,
                Entry::Missing => return Err(missing(self, number)),
                Entry::Branch(entered) => entered,
            };
            fitting += usize::from(!entered.dead);
            let checked = motive(self, entered.at).and_then(|expected| {
                self.offered(
                    node,
                    Offer {
                        arm: Arm::Constructor(number),
                        inside: entered.inside,
                        fields: &entered.fields,
                        hypotheses: &entered.hypotheses,
                        expected: self.expected(expected),
                        dead: entered.dead,
                        given_back: None,
                    },
                    environment,
                    &mut branch,
                )
            });
            self.leave_constructor(&entered);
            if let Some(written_branch) = checked? {
                written.push((number, written_branch));
            }
        }
        if default {
            let expected = motive(self, scrutinee)?;
            let excluded = Excluded {
                former,
                constructors: &constructors,
                numbers: own,
                scrutinee,
                scrutinee_type,
            };
            let (others, written_branch) = self.default_branch(
                node,
                environment,
                expected,
                (constructors.len() - own.len(), taken),
                (scrutinee_term, scrutinee_type),
                excluded,
                &mut hypothesis,
                &mut branch,
            )?;
            fitting += others;
            otherwise = written_branch;
        }
        self.branches_end();
        self.subject_fits(taken, fitting as u32);
        let respecting = if owes {
            let class = *constructors
                .first()
                .ok_or(Wrong::Malformed)
                .map_err(refusal)?;
            let first = written.first().map(|(_, branch)| *branch);
            self.respects(
                node,
                former,
                class,
                environment,
                first,
                &mut motive,
                respects,
            )?
        } else {
            None
        };
        let type_ = motive(self, scrutinee)?;
        let held = self.recursion.branch_held.split_off(held_before);
        let holding = crate::rules::holds::Holding::joined(held);
        let typed = self.typed(node, type_, holding, |builder| match motive_branch {
            Some(motive) => {
                builder.match_respecting(scrutinee_term, motive, &written, otherwise, respecting)
            }
            None => scrutinee_term,
        });
        Ok(typed)
    }

    /// Offers a branch to its driver: a rule that writes opens a binder
    /// for each field and each hypothesis, the hypothesis' type stated
    /// under the names before it, and writes the branch the driver
    /// answers. The body has the type the branch has.
    fn offered<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        offer: Offer<'_, R::Unknown>,
        environment: Environment,
        branch: &mut impl FnMut(&mut Self, Offer<'_, R::Unknown>) -> Result<BranchPart<R::Unknown>, E>,
    ) -> Result<Option<Branch>, E> {
        let opened = self.open_branch(node, offer.fields, offer.hypotheses)?;
        let expected = offer.expected;
        self.run.writing().stand_in(node, offer.inside);
        let answered = branch(self, offer).and_then(|mut answered| {
            let held = answered.body.holding_taken();
            self.part_at::<E>(&answered.body, expected)?;
            self.recursion.branch_held.extend(held.map(|held| *held));
            Ok(answered)
        });
        self.value_ends_path(expected.type_());
        self.run.writing().stand_in(node, environment);
        let answered = answered?;
        Ok(self.close_branch(opened, &answered.names, &answered.body))
    }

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
            opened.variables.extend(self.run.writing().bind(node));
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
            opened.variables.extend(self.run.writing().bind(node));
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
    fn enter_constructor<E: From<Refusal<R::Unknown>>>(
        &mut self,
        former: RigidNode,
        (constructor, number): (Mention, u32),
        has_branch: bool,
        (scrutinee_type, scrutinee, taken): (Value<R::Unknown>, Value<R::Unknown>, Option<u32>),
        environment: Environment,
        hypothesis: &mut impl FnMut(
            &mut Self,
            Hypothesis<'_, R::Unknown>,
        ) -> Result<Option<Value<R::Unknown>>, E>,
    ) -> Result<Entry<R::Unknown>, E> {
        let arm = Arm::Constructor(number);
        let before = self.state.region.refined();
        let fits = self.fit(former, constructor, scrutinee_type, scrutinee, environment)?;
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
                .constructed(former, constructor, environment)
                .map_err(refusal)?;
            let mut equations = self
                .index_equations(former, constructed.type_)
                .map_err(refusal)?;
            equations.push(Equation {
                left: scrutinee,
                right: constructed.value,
                left_type: scrutinee_type,
                right_type: constructed.type_,
            });
            self.unreached_branch_begins();
            let bound =
                self.bind_hypotheses(arm, &constructed, environment, &equations, hypothesis);
            let (inside, hypotheses) = match bound {
                Ok(bound) => bound,
                Err(refused) => {
                    self.branch_ends();
                    return Err(refused);
                }
            };
            return Ok(Entry::Branch(Entered {
                before,
                inside,
                fields: constructed.fields.iter().map(|field| field.0).collect(),
                hypotheses,
                at: scrutinee,
                dead: true,
            }));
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
        let (inside, hypotheses) =
            self.bind_hypotheses(arm, &constructed, environment, &left, hypothesis)?;
        Ok(Entry::Branch(Entered {
            before,
            inside,
            fields,
            hypotheses,
            at: if typed { constructed.value } else { scrutinee },
            dead: false,
        }))
    }

    /// The end of the branch of a constructor entered.
    fn leave_constructor(&mut self, entered: &Entered<R::Unknown>) {
        self.state.region.restore(entered.before);
        self.branch_ends();
    }

    /// The branch of every constructor that has none of its own, where
    /// `others` have none. It binds nothing and refines nothing, and it
    /// does not take the value apart: the use the `match` made of the
    /// scrutinee is the branch's to make (`default_begins`). Which of
    /// those constructors fit is not asked here: each counts as one that
    /// does, the answer is how many, and the replay asks each where rule
    /// 5 needs the number (`fitting`). With none left the branch is no
    /// code.
    #[expect(clippy::too_many_arguments, reason = "the parts of a default branch")]
    fn default_branch<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        environment: Environment,
        expected: Value<R::Unknown>,
        (others, taken): (usize, Option<u32>),
        (scrutinee, scrutinee_type): (Term, Value<R::Unknown>),
        excluded: Excluded<'_, R::Unknown>,
        hypothesis: &mut impl FnMut(
            &mut Self,
            Hypothesis<'_, R::Unknown>,
        ) -> Result<Option<Value<R::Unknown>>, E>,
        branch: &mut impl FnMut(&mut Self, Offer<'_, R::Unknown>) -> Result<BranchPart<R::Unknown>, E>,
    ) -> Result<(usize, Option<Branch>), E> {
        let expected = self.expected(expected);
        if others > 0 {
            self.branch_begins();
            self.default_begins(taken);
        } else {
            self.unreached_branch_begins();
        }
        let bound = self.bind_exclusions(environment, excluded, hypothesis);
        let (inside, hypotheses) = match bound {
            Ok(bound) => bound,
            Err(refused) => {
                self.branch_ends();
                return Err(refused);
            }
        };
        let offer = Offer {
            arm: Arm::Default,
            inside,
            fields: &[],
            hypotheses: &hypotheses,
            expected,
            dead: others == 0,
            given_back: <R::Writing as Writing>::WRITES
                .then(|| self.given_back(scrutinee, scrutinee_type, environment)),
        };
        let written = self.offered(node, offer, environment, branch);
        self.branch_ends();
        Ok((others, written?))
    }

    /// The hypotheses of a default branch: for each constructor that has
    /// a branch of its own, an erased variable of the type the driver
    /// states for it, or none where the driver states none, that the scrutinee is no value of it
    /// (`Stated::Excluded`), which the rule checks by reading
    /// (`states_exclusion`). O(the constructors excluded and their fields
    /// and indices).
    fn bind_exclusions<E: From<Refusal<R::Unknown>>>(
        &mut self,
        environment: Environment,
        excluded: Excluded<'_, R::Unknown>,
        hypothesis: &mut impl FnMut(
            &mut Self,
            Hypothesis<'_, R::Unknown>,
        ) -> Result<Option<Value<R::Unknown>>, E>,
    ) -> Result<WithHypotheses<R::Unknown>, E> {
        let Excluded {
            former,
            constructors,
            numbers,
            scrutinee,
            scrutinee_type,
        } = excluded;
        let parameters = self
            .state
            .parameters(&self.run, former.global())
            .map_err(refusal)?;
        if numbers.is_empty() || former.arguments.map_or(0, |given| given.count) < parameters {
            return Ok((environment, Vec::new()));
        }
        let frame = self.state.region.frame(environment, numbers.len());
        let start = self.state.region.frames[frame.0].start;
        let mut hypotheses = Vec::with_capacity(numbers.len());
        for (position, &number) in numbers.iter().enumerate() {
            let exclusion = Exclusion {
                former,
                constructor: *constructors
                    .get(number as usize)
                    .ok_or(Wrong::BranchCount)
                    .map_err(refusal)?,
                scrutinee,
                scrutinee_type,
            };
            let inside = Environment::of(environment, frame, position as u32);
            self.enter_type();
            let stated = hypothesis(
                self,
                Hypothesis {
                    arm: Arm::Default,
                    position,
                    stated: Stated::Excluded(exclusion),
                    inside,
                },
            );
            self.leave();
            // A branch states all of them or none: none where nothing
            // could state them, as a block with no `Equal`.
            let stated = match stated? {
                Some(stated) => stated,
                None if position == 0 => return Ok((environment, Vec::new())),
                None => return Err(refusal(Wrong::FieldCount)),
            };
            self.states_exclusion(stated, &exclusion)?;
            let variable = self.state.region.local(stated);
            self.bound(variable, Some(Class::Ghost), None, 0);
            self.state.region.give(start + position as u32, variable);
            hypotheses.push(variable);
        }
        Ok((
            Environment::of(environment, frame, numbers.len() as u32),
            hypotheses,
        ))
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
            answer = answer.and(self.levels_aside(|check| check.convert(stated, own))?);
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
                    answer = answer.and(self.levels_aside(|check| check.convert(stated, own))?);
                    let variable = self.bind(&mut tuple)?;
                    self.give(&mut family, variable)?;
                    bound.push(variable);
                }
                let stated = self.parameter(&tuple)?;
                let own = self.excluded_family(exclusion, &bound)?;
                answer = answer.and(self.levels_aside(|check| check.convert(stated, own))?);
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
            answer = answer.and(self.levels_aside(|check| check.convert(stated, of))?);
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
            Conversion::Stuck(unknown) => Err(Refusal::Stuck(unknown)),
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

    /// What a `match` on a class of a quotient owes where its type is no
    /// proposition: for two values `a` and `b` and a proof that they are
    /// related, the branch at `a`, seen at the type of the `match` at the
    /// class of `b`, equals the branch at `b`. The driver answers the
    /// branch at each value and the type of the proof, which is the
    /// `Equal` of the two. Every part stands where nothing is counted,
    /// and no value reads the proof: a `match` on a class takes its
    /// branch as on any constructor (Lean, `quot.cpp`, `quot_reduce_rec`).
    ///
    /// Where the type of the `match` does not depend on the class, the
    /// cast is between two types that convert and is its value, which
    /// gives the plain form of the rule.
    #[expect(
        clippy::too_many_arguments,
        reason = "what a quotient asks of a `match`"
    )]
    fn respects<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        former: RigidNode,
        class: Mention,
        environment: Environment,
        written: Option<Branch>,
        motive: &mut impl FnMut(&mut Self, Value<R::Unknown>) -> Result<Value<R::Unknown>, E>,
        mut respects: impl FnMut(
            &mut Self,
            Respects<'_, R::Unknown>,
        ) -> Result<RespectsPart<R::Unknown>, E>,
    ) -> Result<Option<Branch>, E> {
        let given = former.arguments.unwrap_or(Arguments::NONE);
        let argument = |check: &Self, position| {
            check
                .state
                .region
                .value(given.start + position)
                .ok_or(Wrong::Malformed)
        };
        let of = argument(self, 0).map_err(refusal)?;
        let related = argument(self, 1).map_err(refusal)?;
        let parameters: Vec<_> = (0..given.count)
            .map(|position| argument(self, position))
            .collect::<Result<_, _>>()
            .map_err(refusal)?;
        let (one, other) = (self.state.region.local(of), self.state.region.local(of));
        let pair = self.values(&[one, other]);
        let related = self
            .state
            .applied(&self.run, related, pair)
            .map_err(refusal)?;
        let proof = self.state.region.local(related);
        let names = [one, other, proof];
        let frame = self.state.region.frame(environment, 3);
        let start = self.state.region.frames[frame.0].start;
        for (position, name) in names.iter().enumerate() {
            self.state.region.give(start + position as u32, *name);
        }
        let inside = Environment::of(environment, frame, 3);
        self.enter_type();
        let stated = (|| {
            for name in names {
                self.bound(name, Some(Class::Ghost), None, 0);
            }
            let mut sides = [(one, one, one); 2];
            for (side, value) in sides.iter_mut().zip([one, other]) {
                let mut arguments = parameters.clone();
                arguments.push(value);
                let arguments = self.values(&arguments);
                let at_class = self.state.region.rigid(RigidNode {
                    mention: class,
                    arguments: Some(arguments),
                });
                let type_ = motive(self, at_class)?;
                // The branch is the one written, where the rule wrote it,
                // and the driver reads it otherwise.
                let branch = match written {
                    Some(written) => self
                        .branch_at(written, environment, &[value])
                        .map_err(refusal)?,
                    None => {
                        let RespectsPart::Branch(branch) = respects(
                            self,
                            Respects::Branch {
                                field: value,
                                environment,
                            },
                        )?
                        else {
                            return Err(refusal(Wrong::Malformed));
                        };
                        branch
                    }
                };
                *side = (value, type_, branch);
            }
            let [(_, from, left), (_, to, right)] = sides;
            let equation = Equation {
                left: self.cast_value(from, to, left),
                right,
                left_type: to,
                right_type: to,
            };
            let opened = self.open_branch::<E>(node, &names, &[])?;
            self.run.writing().stand_in(node, inside);
            let answered = respects(
                self,
                Respects::Proof {
                    inside,
                    names,
                    equation: &equation,
                },
            );
            self.run.writing().stand_in(node, environment);
            let RespectsPart::Proof(proof) = answered? else {
                return Err(refusal(Wrong::Malformed));
            };
            self.take(&proof).map_err(refusal)?;
            self.states_equation(proof.type_(), &equation)?;
            Ok(self.close_branch(opened, &[], &proof))
        })();
        self.leave();
        stated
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

    /// The environment of a branch with its hypotheses, and the
    /// hypotheses: a variable for each equation that is one, after the
    /// fields. With none, the environment is that of the fields.
    /// O(the fields and the equations).
    fn bind_hypotheses<E: From<Refusal<R::Unknown>>>(
        &mut self,
        arm: Arm,
        constructed: &Constructed<R::Unknown>,
        environment: Environment,
        equations: &[Equation<R::Unknown>],
        hypothesis: &mut impl FnMut(
            &mut Self,
            Hypothesis<'_, R::Unknown>,
        ) -> Result<Option<Value<R::Unknown>>, E>,
    ) -> Result<WithHypotheses<R::Unknown>, E> {
        let equations = self.one_typed(equations).map_err(refusal)?;
        if equations.is_empty() {
            return Ok((constructed.inside, Vec::new()));
        }
        let fields = constructed.fields.len() as u32;
        let names = fields + equations.len() as u32;
        let frame = self.state.region.frame(environment, names as usize);
        let start = self.state.region.frames[frame.0].start;
        for (field, (variable, _)) in constructed.fields.iter().enumerate() {
            self.state.region.give(start + field as u32, *variable);
        }
        let mut hypotheses = Vec::with_capacity(equations.len());
        for (position, equation) in equations.iter().enumerate() {
            let at = fields + position as u32;
            let inside = Environment::of(environment, frame, at);
            let variable = self.hypothesis_of(arm, position, equation, inside, hypothesis)?;
            self.state.region.give(start + at, variable);
            hypotheses.push(variable);
        }
        Ok((Environment::of(environment, frame, names), hypotheses))
    }

    /// One hypothesis of a branch as a variable: the type the driver
    /// answers for it is the known `Equal` at the type and the two sides
    /// of the equation, and the variable is erased.
    fn hypothesis_of<E: From<Refusal<R::Unknown>>>(
        &mut self,
        arm: Arm,
        position: usize,
        equation: &Equation<R::Unknown>,
        inside: Environment,
        hypothesis: &mut impl FnMut(
            &mut Self,
            Hypothesis<'_, R::Unknown>,
        ) -> Result<Option<Value<R::Unknown>>, E>,
    ) -> Result<Value<R::Unknown>, E> {
        self.enter_type();
        let stated = hypothesis(
            self,
            Hypothesis {
                arm,
                position,
                stated: Stated::Equation(equation),
                inside,
            },
        );
        self.leave();
        let stated = stated?.ok_or(Wrong::FieldCount).map_err(refusal)?;
        self.states_equation(stated, equation)?;
        let variable = self.state.region.local(stated);
        self.bound(variable, Some(Class::Ghost), None, 0);
        Ok(variable)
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
            answer = answer.and(self.levels_aside(|check| check.convert(stated, of))?);
        }
        match answer {
            Conversion::Equal => Ok(()),
            Conversion::Stuck(unknown) => Err(Refusal::Stuck(unknown)),
            Conversion::Different(_) => Err(Wrong::HypothesisType.into()),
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
            && let Some(known) = self.state.region.tags.0.get(&key)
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
            self.state.region.tags.0.insert(key, true);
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
        self.state.region.tags.0.insert(key, meet);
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
        let fields = telescope.map_or(0, |telescope| telescope.count() - parameters);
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

    /// The rule of a statement that takes a value apart by the
    /// constructor of a number: each field is a name of the sequence from
    /// the next statement on, then each hypothesis, and what the
    /// unification defines stays in force to the end of the sequence. `own` and `default` say which
    /// other constructors have a branch, as for a `match`; such a branch
    /// gives the value of the sequence, of the type `expected`. `room` is
    /// told how many names the statement is about to bind, which a driver
    /// that writes the sequence makes room for (`Check::room`) and one
    /// that reads a finished term does not; `stated` walks the type of
    /// the sequence the statement states, where nothing runs, given the
    /// environment before the statement and the type expected, which the
    /// rule checks that one fits, as a `match` states its motive: what a
    /// sequence that stops at the statement is written back at
    /// (`quote.rs`); `bound` is told each field and then each hypothesis;
    /// `hypothesis`, `branch` and `missing` are those of `eliminate`.
    /// The driver gives the answer back at the end of the sequence
    /// (`take_ends`), the last taken first.
    ///
    /// # Errors
    ///
    /// Those of `eliminate`, and `NeverFits` where the constructor does
    /// not fit the type of the value.
    #[expect(clippy::too_many_arguments, reason = "the parts of the statement")]
    pub fn take_statement<E: From<Refusal<R::Unknown>>>(
        &mut self,
        sequence: &mut crate::rules::typing::Sequence<R::Unknown>,
        value: crate::rules::typed::Typed<R::Unknown>,
        subject: &Subject,
        constructor: u32,
        own: &[u32],
        default: bool,
        stated: impl FnOnce(
            &mut Self,
            Environment,
            Value<R::Unknown>,
        ) -> Result<crate::rules::typed::Typed<R::Unknown>, E>
        + Send,
        mut bound: impl FnMut(&mut Self, usize, Value<R::Unknown>) -> Option<Name>,
        mut hypothesis: impl FnMut(
            &mut Self,
            Hypothesis<'_, R::Unknown>,
        ) -> Result<Option<Value<R::Unknown>>, E>,
        mut branch: impl FnMut(&mut Self, Offer<'_, R::Unknown>) -> Result<BranchPart<R::Unknown>, E>
        + Send,
        mut missing: impl FnMut(&mut Self, u32) -> E,
    ) -> Result<(), E> {
        // The other branches give the value of the sequence, which has a
        // type only where one is expected.
        let expected = sequence
            .expected()
            .ok_or(Wrong::SequenceUnexpected)
            .map_err(refusal)?
            .type_();
        self.take(&value).map_err(refusal)?;
        let value_type = value.type_();
        let value_term = self
            .statement_part(sequence.next_at(), 0, &value)
            .map_err(refusal)?;
        let value = self.value(&value).map_err(refusal)?;
        // The other branches stand where the statement does.
        let node = <R::Writing as Writing>::fresh().filter(|_| sequence.writes());
        let mut written = Vec::new();
        let mut otherwise = None;
        let (former, constructors) = self.taken_apart(value_type)?;
        if !own.is_sorted_by(|one, other| one < other)
            || own.binary_search(&constructor).is_ok()
            || constructor as usize >= constructors.len()
            || own
                .last()
                .is_some_and(|last| *last as usize >= constructors.len())
        {
            return Err(refusal(Wrong::BranchCount));
        }
        // The type of the sequence the statement states.
        let before_names = sequence.inside();
        self.enter_type();
        let stated = stated(self, before_names, expected).and_then(|stated| {
            self.take(&stated).map_err(refusal)?;
            Ok(stated)
        });
        self.leave();
        let stated = stated?;
        self.is_sort(stated.type_())?;
        let stated_type = self.value(&stated).map_err(refusal)?;
        self.fits_kept(expected, stated_type)?;
        let type_term = self
            .statement_part(sequence.next_at(), 0, &stated)
            .map_err(refusal)?;
        let environment = sequence.inside();
        // The rest of a block is no branch that could show it gives one
        // value for related values: a class is read by a `match`.
        if self.match_reads(former, value_type, expected)? {
            return Err(refusal(Wrong::Fault(
                crate::rules::count::FaultKind::QuotientRead,
            )));
        }
        self.names_its_value(subject).map_err(refusal)?;
        let taken = self.take_subject(
            subject,
            SubjectKind::Taken {
                type_: value_type,
                constructors: constructors.len() as u32,
                environment: Some(environment),
            },
        );
        self.branches_begin();
        let mut fitting = 1;
        let numbers: Vec<u32> = if default {
            own.to_vec()
        } else {
            (0..constructors.len() as u32).collect()
        };
        let global = |number: u32| constructors[number as usize];
        let subject = (value_type, value, taken);
        for number in numbers {
            if number == constructor {
                continue;
            }
            let has_branch = own.binary_search(&number).is_ok();
            let entered = match self.enter_constructor(
                former,
                (global(number), number),
                has_branch,
                subject,
                environment,
                &mut hypothesis,
            )? {
                Entry::Omitted => continue,
                Entry::Missing => return Err(missing(self, number)),
                Entry::Branch(entered) => entered,
            };
            fitting += usize::from(!entered.dead);
            let offer = Offer {
                arm: Arm::Constructor(number),
                inside: entered.inside,
                fields: &entered.fields,
                hypotheses: &entered.hypotheses,
                expected: self.expected(expected),
                dead: entered.dead,
                given_back: None,
            };
            let checked = match node {
                Some(node) => self.offered(node, offer, environment, &mut branch),
                None => branch(self, offer).and_then(|answered| {
                    self.part_at::<E>(&answered.body, self.expected(expected))?;
                    Ok(None)
                }),
            };
            self.leave_constructor(&entered);
            if let Some(written_branch) = checked? {
                written.push((number, written_branch));
            }
        }
        if default {
            let others = constructors.len() - own.len() - 1;
            // The constructor taken and those with a branch of their own.
            let mut numbers = own.to_vec();
            let at = numbers.partition_point(|&number| number < constructor);
            numbers.insert(at, constructor);
            let excluded = Excluded {
                former,
                constructors: &constructors,
                numbers: &numbers,
                scrutinee: value,
                scrutinee_type: value_type,
            };
            let node = match node {
                Some(node) => node,
                None => Self::read_node(value_term, environment),
            };
            let (count, written_branch) = self.default_branch(
                node,
                environment,
                expected,
                (others, taken),
                (value_term, value_type),
                excluded,
                &mut hypothesis,
                &mut branch,
            )?;
            fitting += count;
            otherwise = written_branch;
        }
        // The branch of the constructor is the rest of the sequence.
        let before = self.state.region.refined();
        let Some(Fitted {
            constructed,
            left,
            defined,
            ..
        }) = self.fit(former, global(constructor), value_type, value, environment)?
        else {
            return Err(refusal(Wrong::NeverFits));
        };
        self.subject_fits(taken, fitting as u32);
        self.branch_begins();
        for (local, value) in defined {
            self.refined(local, value);
        }
        // How many names the statement binds is known here and not
        // before: its fields, and one for each equation left.
        let equations = self.one_typed(&left).map_err(refusal)?;
        self.room(sequence, constructed.fields.len() + equations.len());
        let mut names = Vec::with_capacity(constructed.fields.len() + equations.len());
        for (field, (variable, mark)) in constructed.fields.iter().enumerate() {
            self.give_value(sequence.names_mut(), *variable)
                .map_err(refusal)?;
            names.push(bound(self, field, *variable));
            self.bound_out_of(*variable, *mark, (taken, field as u32), value);
        }
        let fields = constructed.fields.len();
        let mut hypotheses = Vec::with_capacity(equations.len());
        for (position, equation) in equations.iter().enumerate() {
            let inside = sequence.inside();
            let variable = self.hypothesis_of(
                Arm::Constructor(constructor),
                position,
                equation,
                inside,
                &mut hypothesis,
            )?;
            self.give_value(sequence.names_mut(), variable)
                .map_err(refusal)?;
            hypotheses.push(variable);
            names.push(bound(self, fields + position, variable));
        }
        // The statement, then a binder for each name, the type of each
        // hypothesis written under the names before it.
        if <R::Writing as Writing>::WRITES && sequence.writes() {
            let mut types = Vec::with_capacity(hypotheses.len());
            let mut named = names.iter();
            let mut naming = Vec::with_capacity(names.len());
            for (variable, _) in &constructed.fields {
                self.named_in(sequence, named.next().copied().flatten());
                if let Value::Local(local) = *variable {
                    naming.push((local, self.run.writing().depth() - 1));
                }
            }
            for hypothesis in &hypotheses {
                let Value::Local(local) = *hypothesis else {
                    return Err(refusal(Wrong::Malformed));
                };
                let type_ = self.state.region.locals[local.0].type_;
                let written = R::written_back(self, type_, Value::sort(None), &naming);
                types.push(written.map_err(E::from)?);
                self.named_in(sequence, named.next().copied().flatten());
                naming.push((local, self.run.writing().depth() - 1));
            }
            sequence.push_written(luminus_terms::Bound::Take {
                value: value_term,
                type_: type_term,
                constructor,
                count: names.len() as u32,
                hypotheses: types,
                others: written,
                default: otherwise,
            });
        }
        sequence
            .opened
            .push(crate::rules::typing::Opened::Taking(Taking { before }));
        Ok(())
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
    /// more.
    pub fn take_ends(&mut self, taking: Taking<R::Unknown>) {
        self.state.region.restore(taking.before);
        self.branch_ends();
        self.branches_end();
    }
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// The type of a `match` of a finished term.
    #[inline(never)]
    fn infer_match(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let Form::Match {
            scrutinee,
            motive,
            branches,
            default,
            respects,
        } = self.run.root().form(term)
        else {
            return Err(Wrong::Malformed.into());
        };
        let own: Vec<u32> = branches.iter().map(|(number, _)| number).collect();
        let default = default.is_some();
        let motive = self.run.root().branch_form(motive);
        if motive.names.len() != 1 {
            return Err(Wrong::BinderCount.into());
        }
        let motive = motive.body;
        let subject = self.subject();
        let scrutinee = self.infer(scrutinee, environment)?;
        let mut read = Asked::new(usize::from(respects.is_some()));
        let typed = self.eliminate(
            Self::read_node(term, environment),
            scrutinee,
            &subject,
            &own,
            default,
            |check, inside, _| Ok(Motive::Family(check.infer(motive, inside)?)),
            |check, hypothesis| check.stated_hypothesis(term, None, &hypothesis),
            |check, offer| check.branch(term, None, &offer),
            |_, _| Wrong::MissingBranch.into(),
            |check, asked| {
                // A proof the term lacks is said by the rule of the part.
                if matches!(asked, Respects::Proof { .. }) && respects.is_some() {
                    read.ask(0)?;
                }
                check.stated_respects(term, &asked)
            },
        )?;
        read.whole()?;
        Ok(typed)
    }

    /// The branch of an arm of a `match` of a finished term, or of the
    /// statement at a cursor of a sequence of one; none where the arm
    /// has no branch.
    fn branch_of(
        &self,
        term: Term,
        statement: Option<StatementCursor>,
        arm: Arm,
    ) -> Result<Option<luminus_terms::Branch>, Wrong> {
        let (branches, default) = match (self.run.root().form(term), statement) {
            (
                Form::Match {
                    branches, default, ..
                },
                None,
            ) => (branches, default),
            (Form::Sequence { statements, .. }, Some(cursor)) => match statements.read(cursor) {
                Some((
                    SequenceStatement::Take {
                        others, default, ..
                    },
                    _,
                )) => (others, default),
                _ => return Err(Wrong::Malformed),
            },
            _ => return Err(Wrong::Malformed),
        };
        Ok(match arm {
            Arm::Constructor(number) => branches.get(number),
            Arm::Default => default,
            Arm::Motive | Arm::Respects => None,
        })
    }

    /// A branch a rule offers, of a `match` of a finished term or of the
    /// statement at a cursor of a sequence of one: it binds the fields
    /// and the hypotheses offered, and its body has the type expected.
    pub(super) fn branch(
        &mut self,
        term: Term,
        statement: Option<StatementCursor>,
        offer: &Offer<'_, R::Unknown>,
    ) -> Rule<'s, BranchPart<R::Unknown>, R> {
        let branch = self.branch_of(term, statement, offer.arm)?;
        let form = self
            .run
            .root()
            .branch_form(branch.ok_or(Wrong::MissingBranch)?);
        if form.names.len() != offer.fields.len() + offer.hypotheses.len()
            || form.hypotheses.len() != offer.hypotheses.len()
        {
            return Err(Wrong::FieldCount.into());
        }
        let body = form.body;
        Ok(BranchPart {
            names: Vec::new(),
            body: self.check(body, offer.inside, offer.expected.type_())?,
        })
    }

    /// What a `match` of a finished term on a class of a quotient holds
    /// of what the rule asks: its branch at a value, or the type of its
    /// proof that related values give one value.
    fn stated_respects(
        &mut self,
        term: Term,
        respects: &Respects<'_, R::Unknown>,
    ) -> Rule<'s, RespectsPart<R::Unknown>, R> {
        match *respects {
            Respects::Branch { field, environment } => {
                let branch = self.branch_of(term, None, Arm::Constructor(0))?;
                let branch = branch.ok_or(Wrong::MissingBranch)?;
                Ok(RespectsPart::Branch(self.branch_at(
                    branch,
                    environment,
                    &[field],
                )?))
            }
            Respects::Proof { inside, .. } => {
                let Form::Match {
                    respects: Some(proof),
                    ..
                } = self.run.root().form(term)
                else {
                    return Err(Wrong::Fault(crate::rules::count::FaultKind::QuotientRead).into());
                };
                let form = self.run.root().branch_form(proof);
                if form.names.len() != 3 || !form.hypotheses.is_empty() {
                    return Err(Wrong::BinderCount.into());
                }
                let body = form.body;
                Ok(RespectsPart::Proof(self.infer(body, inside)?))
            }
        }
    }

    /// The type a finished term states for a hypothesis a rule asks of:
    /// the branch of the arm states it, or, for the constructor a
    /// statement takes a value apart by, the statement.
    pub(super) fn stated_hypothesis(
        &mut self,
        term: Term,
        statement: Option<StatementCursor>,
        hypothesis: &Hypothesis<'_, R::Unknown>,
    ) -> Rule<'s, Option<Value<R::Unknown>>, R> {
        let taken = match (self.run.root().form(term), statement) {
            (Form::Sequence { statements, .. }, Some(cursor)) => match statements.read(cursor) {
                Some((
                    SequenceStatement::Take {
                        constructor,
                        hypotheses,
                        ..
                    },
                    _,
                )) if hypothesis.arm == Arm::Constructor(constructor) => Some(hypotheses),
                _ => None,
            },
            _ => None,
        };
        let stated = match taken {
            Some(stated) => stated,
            None => {
                let branch = self.branch_of(term, statement, hypothesis.arm)?;
                self.run
                    .root()
                    .branch_form(branch.ok_or(Wrong::MissingBranch)?)
                    .hypotheses
            }
        };
        // A default branch that states no hypothesis has none.
        if hypothesis.arm == Arm::Default && stated.is_empty() {
            return Ok(None);
        }
        if hypothesis.position >= stated.len() {
            return Err(Wrong::FieldCount.into());
        }
        // The stated type is typed, and a type, before the rule compares
        // it with its equation: conversion skips a part of it that is a
        // proof, which no rule would read otherwise.
        let type_ = stated.get(hypothesis.position);
        let typed = self.infer(type_, hypothesis.inside)?;
        self.is_sort(typed.type_())?;
        Ok(Some(self.value(&typed)?))
    }
}

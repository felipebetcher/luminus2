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
//! no code: it is checked where nothing is counted, with its fields as
//! variables and nothing refined, and is no path of the `match`.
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

use luminus_terms::{Class, Declaration};

use crate::check::Check;
use crate::count::{Subject, SubjectKind};
use crate::evaluate::Arm;
use crate::mentions::{Mentions, Met, Walk};
use crate::run::{Part, Refusal, Run, Wrong};
use crate::typing::{Sequence, Telescope};
use crate::unify::{Equation, Fit};
use crate::value::{Arguments, Environment, Global, Refinement, RigidNode, Value};

/// A branch a rule asks its driver to check.
#[derive(Debug)]
pub struct Offer<'a, U> {
    /// The constructor of the branch, or the default branch.
    pub arm: Arm,
    /// The environment of the branch: its fields inside that of the
    /// `match`.
    pub inside: Environment,
    /// The fields the branch binds, each a variable, or what the
    /// unification defined it as.
    pub fields: &'a [Value<U>],
    /// The type the branch has.
    pub expected: Value<U>,
    /// The equations the unification left, in order.
    pub left: &'a [Equation<U>],
    /// Whether the constructor does not fit, so that the branch is no
    /// code.
    pub dead: bool,
}

/// A statement that took a value apart, until the end of its sequence
/// (`Check::take_ends`).
#[derive(Debug)]
#[must_use]
pub struct Taking<U> {
    before: Option<Refinement<U>>,
}

/// A constructor that fits the type of a scrutinee.
struct Fitted<U> {
    constructed: Constructed<U>,
    /// The equations left, in order.
    left: Vec<Equation<U>>,
    /// The variables the unification defined, which are in force.
    defined: Vec<(crate::value::Local<U>, Value<U>)>,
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
    /// motive at a value; `branch` checks a branch offered; `missing`
    /// answers the error for a constructor that fits and has no branch.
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
        scrutinee_type: Value<R::Unknown>,
        scrutinee: Value<R::Unknown>,
        subject: &Subject,
        environment: Environment,
        own: &[u32],
        default: bool,
        motive_sort: impl FnOnce(
            &mut Self,
            Environment,
            Value<R::Unknown>,
        ) -> Result<Value<R::Unknown>, E>,
        mut motive: impl FnMut(&mut Self, Value<R::Unknown>) -> Result<Value<R::Unknown>, E>,
        mut branch: impl FnMut(&mut Self, Offer<'_, R::Unknown>) -> Result<(), E>,
        mut missing: impl FnMut(&mut Self, u32) -> E,
    ) -> Result<Value<R::Unknown>, E> {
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
            },
        );
        self.enter_erased();
        let sort = motive_sort(self, with_variable, variable);
        self.leave();
        self.is_sort(sort?)?;
        // What may be read out of a proof, and of a class of a quotient.
        let at_variable = motive(self, variable)?;
        self.match_reads(former, scrutinee_type, at_variable)?;

        self.branches_begin();
        let mut fitting = 0;
        let numbers: Vec<u32> = if default {
            own.to_vec()
        } else {
            (0..constructors.len() as u32).collect()
        };
        for number in numbers {
            let has_branch = own.binary_search(&number).is_ok();
            let global = Global {
                source: former.global.source,
                member: constructors[number as usize],
            };
            let before = self.state.region.refined();
            let fits = self.fit(former, global, scrutinee_type, scrutinee, environment)?;
            let Some(Fitted {
                constructed,
                left,
                defined,
                typed,
            }) = fits
            else {
                if has_branch {
                    // No value of the constructor is at this type: its
                    // branch is no code and no path.
                    let constructed = self
                        .constructed(former, global, environment)
                        .map_err(refusal)?;
                    let expected = motive(self, scrutinee)?;
                    let fields: Vec<_> = constructed.fields.iter().map(|field| field.0).collect();
                    self.enter_erased();
                    let checked = branch(
                        self,
                        Offer {
                            arm: Arm::Constructor(number),
                            inside: constructed.inside,
                            fields: &fields,
                            expected,
                            left: &[],
                            dead: true,
                        },
                    );
                    self.leave();
                    checked?;
                }
                continue;
            };
            fitting += 1;
            if !has_branch {
                self.state.region.restore(before);
                return Err(missing(self, number));
            }
            self.branch_begins();
            for (local, value) in defined {
                self.refined(local, value);
            }
            let mut fields = Vec::with_capacity(constructed.fields.len());
            for (field, (variable, mark)) in constructed.fields.iter().enumerate() {
                self.bound(*variable, *mark, taken, field as u32);
                self.taken_from(*variable, scrutinee);
                fields.push(*variable);
            }
            let at = if typed { constructed.value } else { scrutinee };
            let checked = motive(self, at).and_then(|expected| {
                branch(
                    self,
                    Offer {
                        arm: Arm::Constructor(number),
                        inside: constructed.inside,
                        fields: &fields,
                        expected,
                        left: &left,
                        dead: false,
                    },
                )
            });
            self.state.region.restore(before);
            checked?;
            self.branch_ends();
        }
        if default {
            let expected = motive(self, scrutinee)?;
            let offer = |dead| Offer {
                arm: Arm::Default,
                inside: environment,
                fields: &[],
                expected,
                left: &[],
                dead,
            };
            if own.len() < constructors.len() {
                // Which of the constructors left fit is not asked: each
                // counts as one that does.
                fitting += constructors.len() - own.len();
                self.branch_begins();
                branch(self, offer(false))?;
                self.branch_ends();
            } else {
                self.enter_erased();
                let checked = branch(self, offer(true));
                self.leave();
                checked?;
            }
        }
        self.branches_end();
        self.subject_fits(taken, fitting as u32);
        motive(self, scrutinee)
    }

    /// The `type` a value taken apart is of, and its constructors: a
    /// `type` that is no record.
    fn taken_apart<E: From<Refusal<R::Unknown>>>(
        &mut self,
        type_: Value<R::Unknown>,
    ) -> Result<(RigidNode, Vec<luminus_terms::Member>), E> {
        let former = match self.weak_head(type_).map_err(refusal)? {
            Value::Rigid(rigid) => self.state.region.rigids[rigid.0],
            other => return Err(self.refuse(other, Wrong::NotAnInductive).into()),
        };
        let Some(Declaration::Former { parameters, .. }) =
            self.state.declaration(&self.run, former.global, Part::Kind)
        else {
            return Err(refusal(Wrong::NotAnInductive));
        };
        let constructors = self.state.constructors(&self.run, former.global);
        let given = former.arguments.map_or(0, |given| given.count);
        // A record is read by its fields. A class of a quotient is no
        // record: a `match` alone reads its value.
        let quotient = self.is_known(former.global, |known| {
            matches!(known, luminus_terms::Known::Quotient { .. })
        });
        if constructors.len() == 1 && given == parameters && !quotient {
            return Err(refusal(Wrong::RecordMatched));
        }
        Ok((former, constructors))
    }

    /// Whether a constructor fits the type of a scrutinee. None where it
    /// does not; otherwise what its branch is checked with, the variables
    /// defined being in force.
    fn fit<E: From<Refusal<R::Unknown>>>(
        &mut self,
        former: RigidNode,
        constructor: Global,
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
        let parameters = self.state.parameters(&self.run, former.global)?;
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
        let declared =
            self.state
                .declared_type(&self.run, former.global, former.at, former.site)?;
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
        let constructors = self.state.constructors(&self.run, former);
        if constructors.len() < 2 {
            return Ok(false);
        }
        let key = (former.source.0, former.member);
        if let Some(known) = self.state.region.tags.get(&key) {
            return Ok(*known);
        }
        let root = self.state.root;
        let parameters = self.state.parameters(&self.run, former)?;
        let declared = self.state.declared_type(&self.run, former, root, None)?;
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
            global: former,
            at: root,
            site: None,
            arguments: Some(arguments),
        };
        let global = |member| Global {
            source: former.source,
            member,
        };
        let mut meet = false;
        'pairs: for (number, &one) in constructors.iter().enumerate() {
            for &other in &constructors[number + 1..] {
                let before = self.state.region.refined();
                let one = self.constructed(node, global(one), crate::value::Environment::EMPTY)?;
                let other =
                    self.constructed(node, global(other), crate::value::Environment::EMPTY)?;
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
            self.state.declaration(&self.run, former.global, Part::Kind),
            Some(Declaration::Former { .. })
        ))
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
            self.state.declaration(&self.run, former.global, Part::Kind)
        else {
            return Ok(None);
        };
        let constructors = self.state.constructors(&self.run, former.global);
        let Some(&member) = constructors.get(number as usize) else {
            return Ok(None);
        };
        let constructor = Global {
            source: former.global.source,
            member,
        };
        Ok(self.fields_of(former, constructor)?.0)
    }

    /// The binders of a constructor of a `type` applied, the parameters
    /// of the type given: its fields are those left. None for a
    /// constructor with no binder.
    pub(crate) fn fields_of(
        &mut self,
        former: RigidNode,
        constructor: Global,
    ) -> Result<(Option<Telescope>, Value<R::Unknown>), Wrong> {
        let parameters = self.state.parameters(&self.run, former.global)?;
        let given = former.arguments.unwrap_or(Arguments::NONE);
        if given.count < parameters {
            return Err(Wrong::FieldCount);
        }
        let declared = self
            .state
            .declared_type(&self.run, constructor, former.at, former.site)?;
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
        constructor: Global,
        environment: Environment,
    ) -> Result<Constructed<R::Unknown>, Wrong> {
        let parameters = self.state.parameters(&self.run, former.global)?;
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
            global: constructor,
            arguments: (given.count > 0).then_some(given),
            ..former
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
    /// the next statement on, and what the unification defines stays in
    /// force to the end of the sequence. `own` and `default` say which
    /// other constructors have a branch, as for a `match`; such a branch
    /// gives the value of the sequence, of the type `expected`. `bound` is
    /// told each field; `branch` and `missing` are those of `eliminate`.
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
        sequence: &mut Sequence,
        value_type: Value<R::Unknown>,
        value: Value<R::Unknown>,
        subject: &Subject,
        constructor: u32,
        own: &[u32],
        default: bool,
        expected: Value<R::Unknown>,
        mut bound: impl FnMut(&mut Self, usize, Value<R::Unknown>),
        mut branch: impl FnMut(&mut Self, Offer<'_, R::Unknown>) -> Result<(), E>,
        mut missing: impl FnMut(&mut Self, u32) -> E,
    ) -> Result<Taking<R::Unknown>, E> {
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
        let environment = sequence.inside();
        self.names_its_value(subject).map_err(refusal)?;
        let taken = self.take_subject(
            subject,
            SubjectKind::Taken {
                type_: value_type,
                constructors: constructors.len() as u32,
            },
        );
        self.branches_begin();
        let mut fitting = 1;
        let numbers: Vec<u32> = if default {
            own.to_vec()
        } else {
            (0..constructors.len() as u32).collect()
        };
        for number in numbers {
            if number == constructor {
                continue;
            }
            let has_branch = own.binary_search(&number).is_ok();
            let global = Global {
                source: former.global.source,
                member: constructors[number as usize],
            };
            let before = self.state.region.refined();
            let Some(Fitted {
                constructed,
                left,
                defined,
                ..
            }) = self.fit(former, global, value_type, value, environment)?
            else {
                if has_branch {
                    let constructed = self
                        .constructed(former, global, environment)
                        .map_err(refusal)?;
                    let fields: Vec<_> = constructed.fields.iter().map(|field| field.0).collect();
                    self.enter_erased();
                    let checked = branch(
                        self,
                        Offer {
                            arm: Arm::Constructor(number),
                            inside: constructed.inside,
                            fields: &fields,
                            expected,
                            left: &[],
                            dead: true,
                        },
                    );
                    self.leave();
                    checked?;
                }
                continue;
            };
            fitting += 1;
            if !has_branch {
                self.state.region.restore(before);
                return Err(missing(self, number));
            }
            self.branch_begins();
            for (local, value) in defined {
                self.refined(local, value);
            }
            let mut fields = Vec::with_capacity(constructed.fields.len());
            for (field, (variable, mark)) in constructed.fields.iter().enumerate() {
                self.bound(*variable, *mark, taken, field as u32);
                self.taken_from(*variable, value);
                fields.push(*variable);
            }
            let checked = branch(
                self,
                Offer {
                    arm: Arm::Constructor(number),
                    inside: constructed.inside,
                    fields: &fields,
                    expected,
                    left: &left,
                    dead: false,
                },
            );
            self.state.region.restore(before);
            checked?;
            self.branch_ends();
        }
        if default {
            let offer = |dead| Offer {
                arm: Arm::Default,
                inside: environment,
                fields: &[],
                expected,
                left: &[],
                dead,
            };
            if own.len() + 1 < constructors.len() {
                fitting += constructors.len() - own.len() - 1;
                self.branch_begins();
                branch(self, offer(false))?;
                self.branch_ends();
            } else {
                self.enter_erased();
                let checked = branch(self, offer(true));
                self.leave();
                checked?;
            }
        }
        // The branch of the constructor is the rest of the sequence.
        let global = Global {
            source: former.global.source,
            member: constructors[constructor as usize],
        };
        let before = self.state.region.refined();
        let Some(Fitted {
            constructed,
            defined,
            ..
        }) = self.fit(former, global, value_type, value, environment)?
        else {
            return Err(refusal(Wrong::NeverFits));
        };
        self.subject_fits(taken, fitting as u32);
        self.branch_begins();
        for (local, value) in defined {
            self.refined(local, value);
        }
        for (field, (variable, mark)) in constructed.fields.iter().enumerate() {
            self.give_value(sequence, *variable).map_err(refusal)?;
            bound(self, field, *variable);
            self.bound(*variable, *mark, taken, field as u32);
            self.taken_from(*variable, value);
        }
        Ok(Taking { before })
    }

    /// The refinement in force, the innermost: what the branches around
    /// what is checked now learned. A driver that leaves work for later
    /// keeps it, and stands under it again when it takes the work up
    /// (`refine_to`).
    #[must_use]
    pub fn refinement(&self) -> Option<Refinement<R::Unknown>> {
        self.state.region.refined()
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

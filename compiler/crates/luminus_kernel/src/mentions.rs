//! Whether a value mentions something: a variable, or a member of a block.
//!
//! The unification of indices asks it before it defines a variable
//! (`unify.rs`), positivity asks it of a part where a type being defined
//! may not stand (`positive.rs`), and an elaborator asks it of what it
//! would solve an unknown with.
//!
//! A value is walked as it stands, with what is suspended computed and
//! nothing opened but a binding, whose value is walked in its place. A
//! function, a function type, a tuple type, a `match` that waits and a
//! sequence that waits hold a term and an environment: the term is read
//! as written, and each variable it reads of the environment is walked
//! as a value. So nothing is evaluated under a binder, and what is found
//! is what is written: a mention that computing would remove still
//! counts. Agda's occurs check reads the term the same way, and
//! normalizes only where it fails (`TypeChecking/Rules/LHS/Unify.hs`,
//! `solutionStep`).
//!
//! A variable with no value, bound after a given one, is walked through
//! its type too where the walk is asked to: defining `x` as a term whose
//! variable `y` has `x` in its type would leave no order for the two
//! (Agda, `TypeChecking/Telescope.hs`, `instantiateTelescope`).
//!
//! Time and space: O(1) for each value, each term and environment, and
//! each variable met, once each.

use std::collections::HashSet;

use luminus_structures::WordBuildHasher;
use luminus_terms::{Declaration, Default, Form, SequenceStatement, Term};

use crate::check::Check;
use crate::run::{Part, Run, Wrong};
use crate::value::{
    Arguments, ClosureNode, Elimination, Environment, Global, Head, Instance, Local, Value,
};

/// What a walk met that it may be looking for.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Met<U> {
    Local(Local<U>),
    Global(Global),
}

/// How a value mentions what is looked for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Mentions<U> {
    No,
    /// Somewhere that computing may remove: under a call, in a type, in
    /// the type of a variable.
    Somewhere,
    /// It waits on an unknown, whose solution may mention it.
    Waits(U),
    /// Under constructors and tuples only.
    UnderConstructors,
}

impl<U: Copy> Mentions<U> {
    fn and(self, other: Self) -> Self {
        let rank = |mentions: Self| match mentions {
            Self::No => 0,
            Self::Somewhere => 1,
            Self::Waits(_) => 2,
            Self::UnderConstructors => 3,
        };
        if rank(other) > rank(self) {
            other
        } else {
            self
        }
    }
}

/// One walk: what was visited, and what is asked of it.
pub(crate) struct Walk<'a, U> {
    sought: &'a mut dyn FnMut(Met<U>) -> bool,
    /// The variables with no value made after this many were are walked
    /// through their types too.
    types_after: Option<usize>,
    /// Whether the parameters of a constructor are passed over: they
    /// are the arguments of its type, which a value does not hold.
    values_only: bool,
    values: HashSet<(Value<U>, bool), WordBuildHasher>,
    terms: HashSet<(Instance, Term, Environment, u32, u32), WordBuildHasher>,
}

impl<'a, U: Copy + Eq + std::hash::Hash> Walk<'a, U> {
    pub(crate) fn new(sought: &'a mut dyn FnMut(Met<U>) -> bool) -> Self {
        Self {
            sought,
            types_after: None,
            values_only: false,
            values: HashSet::default(),
            terms: HashSet::default(),
        }
    }

    /// Walks through the type of each variable with no value that was
    /// made after `local`.
    pub(crate) fn through_types_after(mut self, local: Local<U>) -> Self {
        self.types_after = Some(local.0.index() + 1);
        self
    }
}

impl<U> Walk<'_, U> {
    /// Walks through the type of every variable with no value.
    pub(crate) fn through_every_type(mut self) -> Self {
        self.types_after = Some(0);
        self
    }

    /// Passes over the parameters of each constructor.
    pub(crate) fn values_only(mut self) -> Self {
        self.values_only = true;
        self
    }
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// How a value mentions what a walk looks for. `under_constructors`
    /// says the value stands under constructors and tuples only.
    pub(crate) fn mentions(
        &mut self,
        walk: &mut Walk<'_, R::Unknown>,
        value: Value<R::Unknown>,
        under_constructors: bool,
    ) -> Result<Mentions<R::Unknown>, Wrong> {
        let value = self.state.force(&self.run, value)?;
        if !walk.values.insert((value, under_constructors)) {
            return Ok(Mentions::No);
        }
        let found = |under: bool| {
            if under {
                Mentions::UnderConstructors
            } else {
                Mentions::Somewhere
            }
        };
        self.nested(|check| match value {
            Value::Sort(..) | Value::Suspended(_) => Ok(Mentions::No),
            Value::Local(local) => check.mentions_local(walk, local, under_constructors),
            Value::Unknown(flexible) => Ok(Mentions::Waits(
                check.state.region.flexibles[flexible.0].unknown,
            )),
            Value::Rigid(rigid) => {
                let rigid = check.state.region.rigids[rigid.0];
                if (walk.sought)(Met::Global(rigid.global)) {
                    return Ok(found(under_constructors));
                }
                let Some(arguments) = rigid.arguments else {
                    return Ok(Mentions::No);
                };
                // The fields of a constructor are data; its parameters,
                // and the arguments of a former, are not.
                let (from, fields_from) =
                    match check
                        .state
                        .declaration(&check.run, rigid.global, Part::Kind)
                    {
                        Some(Declaration::Constructor { former, .. }) => {
                            let former = Global {
                                source: rigid.global.source,
                                member: former,
                            };
                            let parameters = check.state.parameters(&check.run, former)?;
                            (if walk.values_only { parameters } else { 0 }, parameters)
                        }
                        _ => (0, arguments.count),
                    };
                check.mentions_arguments(walk, arguments, from, fields_from, under_constructors)
            }
            Value::Tuple(tuple) => {
                let fields = check.state.region.tuples[tuple.0].fields;
                check.mentions_arguments(walk, fields, 0, 0, under_constructors)
            }
            Value::FunctionType(closure) | Value::Function(closure) | Value::TupleType(closure) => {
                let node = check.state.region.closures[closure.0];
                check.mentions_term(walk, node)
            }
            Value::Neutral(neutral) => {
                let node = check.state.region.neutrals[neutral.0];
                let mut mentions = match node.of {
                    Some(of) => check.mentions(walk, Value::Neutral(of), false)?,
                    None => match node.head {
                        Head::Local(local) => check.mentions_local(walk, local, false)?,
                        Head::Unknown(flexible) => {
                            Mentions::Waits(check.state.region.flexibles[flexible.0].unknown)
                        }
                        Head::Definition { global, .. } => {
                            if (walk.sought)(Met::Global(global)) {
                                Mentions::Somewhere
                            } else {
                                Mentions::No
                            }
                        }
                    },
                };
                mentions = mentions.and(match node.elimination {
                    Some(Elimination::Apply(arguments)) => {
                        check.mentions_arguments(walk, arguments, 0, arguments.count, false)?
                    }
                    Some(Elimination::Match(closure) | Elimination::Take(closure, _)) => {
                        let node = check.state.region.closures[closure.0];
                        check.mentions_term(walk, node)?
                    }
                    Some(Elimination::Project(_)) | None => Mentions::No,
                });
                Ok(mentions)
            }
        })
    }

    /// A variable: what is looked for, a binding walked as its value, or
    /// a variable bound late enough that its type is walked.
    fn mentions_local(
        &mut self,
        walk: &mut Walk<'_, R::Unknown>,
        local: Local<R::Unknown>,
        under_constructors: bool,
    ) -> Result<Mentions<R::Unknown>, Wrong> {
        if (walk.sought)(Met::Local(local)) {
            return Ok(if under_constructors {
                Mentions::UnderConstructors
            } else {
                Mentions::Somewhere
            });
        }
        let node = self.state.region.locals[local.0];
        match node.value {
            Some(value) => self.mentions(walk, value, under_constructors),
            None if walk
                .types_after
                .is_some_and(|after| local.0.index() >= after) =>
            {
                let mentions = self.mentions(walk, node.type_, false)?;
                Ok(match mentions {
                    Mentions::UnderConstructors => Mentions::Somewhere,
                    other => other,
                })
            }
            None => Ok(Mentions::No),
        }
    }

    /// The values of a run from `from` on: those from `fields_from` on
    /// stand under constructors where the run does.
    fn mentions_arguments(
        &mut self,
        walk: &mut Walk<'_, R::Unknown>,
        arguments: Arguments,
        from: u32,
        fields_from: u32,
        under_constructors: bool,
    ) -> Result<Mentions<R::Unknown>, Wrong> {
        let mut mentions = Mentions::No;
        for position in from..arguments.count {
            let Some(value) = self.state.region.value(arguments.start + position) else {
                continue;
            };
            let under = under_constructors && position >= fields_from;
            mentions = mentions.and(self.mentions(walk, value, under)?);
        }
        Ok(mentions)
    }

    /// A term read in an environment, as written: each member it
    /// mentions, and each value of the environment it reads.
    pub(crate) fn mentions_term(
        &mut self,
        walk: &mut Walk<'_, R::Unknown>,
        closure: ClosureNode,
    ) -> Result<Mentions<R::Unknown>, Wrong> {
        let ClosureNode {
            instance,
            environment,
            ..
        } = closure;
        let mut mentions = Mentions::No;
        // A term, how many binders of its own stand around it, and by how
        // much its variables are raised: the solution of an unknown is
        // written outside the binders opened since the unknown was made.
        let mut work = vec![(closure.term, 0u32, 0u32)];
        while let Some((term, depth, raised)) = work.pop() {
            self.state.step()?;
            if !walk
                .terms
                .insert((instance, term, environment, depth, raised))
            {
                continue;
            }
            // What is read of the environment, or of another block, is
            // walked with nothing of the term held.
            let leaf = match self.state.form(&self.run, instance, term) {
                Form::Variable(index) => Some(Ok(index)),
                Form::Mention(target, _) => Some(Err(target)),
                _ => None,
            };
            match leaf {
                Some(Ok(index)) => {
                    let Some(outside) = (index + raised).checked_sub(depth) else {
                        continue;
                    };
                    if let Ok(value) = self.state.lookup(environment, outside) {
                        mentions = mentions.and(match self.mentions(walk, value, false)? {
                            Mentions::UnderConstructors => Mentions::Somewhere,
                            other => other,
                        });
                    }
                    continue;
                }
                Some(Err(target)) => {
                    let global = self.state.resolve(&self.run, instance, target);
                    if (walk.sought)(Met::Global(global)) {
                        mentions = mentions.and(Mentions::Somewhere);
                    }
                    continue;
                }
                None => {}
            }
            let branch = |check: &Self, branch| {
                let form = check.state.branch_form(&check.run, instance, branch);
                (form.body, form.names.len() as u32)
            };
            match self.state.form(&self.run, instance, term) {
                Form::Variable(_) | Form::Mention(..) => {}
                Form::Sort(..) => {}
                Form::Unknown { unknown, under } => match self.run.solution(unknown) {
                    Some(solution) => work.push((solution, depth, raised + under)),
                    None => mentions = mentions.and(Mentions::Waits(unknown)),
                },
                Form::FunctionType {
                    binders,
                    result: inside,
                    ..
                }
                | Form::Function {
                    binders,
                    body: inside,
                    ..
                } => {
                    for position in 0..binders.len() {
                        let binder = binders.get(position);
                        work.push((binder.type_, depth + position as u32, raised));
                        if let Default::Given(default) = binder.default {
                            work.push((default, depth + position as u32, raised));
                        }
                    }
                    work.push((inside, depth + binders.len() as u32, raised));
                }
                Form::TupleType { binders } => {
                    for position in 0..binders.len() {
                        let binder = binders.get(position);
                        work.push((binder.type_, depth + position as u32, raised));
                        if let Default::Given(default) = binder.default {
                            work.push((default, depth + position as u32, raised));
                        }
                    }
                }
                Form::Application {
                    function,
                    arguments,
                } => {
                    work.push((function, depth, raised));
                    work.extend(arguments.iter().map(|argument| (argument, depth, raised)));
                }
                Form::Match {
                    scrutinee,
                    motive,
                    branches,
                    default,
                } => {
                    work.push((scrutinee, depth, raised));
                    let branches = std::iter::once(motive)
                        .chain(branches.iter().map(|(_, branch)| branch))
                        .chain(default);
                    for (body, names) in branches.map(|form| branch(self, form)) {
                        work.push((body, depth + names, raised));
                    }
                }
                Form::Sequence { statements, result } => {
                    let mut before = depth;
                    for statement in statements.iter() {
                        match statement {
                            SequenceStatement::Bind { type_, value, .. } => {
                                work.push((type_, before, raised));
                                work.push((value, before, raised));
                            }
                            SequenceStatement::Open { value, .. } => {
                                work.push((value, before, raised));
                            }
                            SequenceStatement::Take {
                                value,
                                others,
                                default,
                                ..
                            } => {
                                work.push((value, before, raised));
                                let others = others.iter().map(|(_, other)| other).chain(default);
                                for (body, names) in others.map(|form| branch(self, form)) {
                                    work.push((body, before + names, raised));
                                }
                            }
                        }
                        before += statement.slots();
                    }
                    work.push((result, before, raised));
                }
                Form::Tuple { fields } => {
                    work.extend(fields.iter().map(|field| (field, depth, raised)));
                }
                Form::Projection { value, .. } => work.push((value, depth, raised)),
            }
        }
        Ok(mentions)
    }
}

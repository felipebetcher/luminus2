//! Quote: a value written back as a term.
//!
//! A value is read one level at a time (`luminus_kernel::Shape`) and each
//! level written with the builder. A function and a function type are
//! read under new variables for their binders. A definition is left as
//! written, a mention and its arguments, and opened only where a variable
//! out of scope stands under it, which opening may compute away
//! (smalltt, `README.md`: a solution is quoted with no definition
//! unfolded). A mention keeps the site its value stands at: the site as
//! written for a mention of the block in work, and for a mention read
//! inside another block the path of that reading and the site
//! (`scratchpad/foundation/levels.md`).
//!
//! A variable is written by the level of its binder, which the scope
//! keeps. Where the term is for the solution of an unknown, the builder
//! stands at the depth of the unknown's scope and each variable is checked
//! against that scope in O(1) (`elaboration.rs`).
//!
//! Time: O(the size of the value as a tree), and for each variable and
//! each unknown O(1). Space: the term. Nothing costs in the scope.

use luminus_kernel::{
    Arguments, DefaultShape, EliminationShape, Environment, HeadShape, Instance, Local, Mentioned,
    Neutral, Refusal, Shape, Value, Wrong,
};
use luminus_terms::{Binder, Default, Site, Target as Mention, Term, Unknown};

use crate::elaboration::Ck;

/// Where the term of a quote stands.
#[derive(Clone, Copy)]
pub(crate) enum Target {
    /// In the scope as it is now.
    Here,
    /// In the scope of an unknown, as its solution.
    ScopeOf(Unknown),
}

/// Why a value is not written in a scope.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Escape {
    /// It mentions a variable that is not in the scope.
    OutOfScope,
    /// It mentions the unknown it would solve.
    Occurs,
    /// It holds an unknown that is not read in its own scope, or whose
    /// scope is another: it is written once that unknown is solved.
    Waits(Unknown),
    Wrong(Wrong),
}

impl From<Wrong> for Escape {
    fn from(wrong: Wrong) -> Self {
        Self::Wrong(wrong)
    }
}

impl From<Refusal<Unknown>> for Escape {
    fn from(refusal: Refusal<Unknown>) -> Self {
        match refusal {
            Refusal::Stuck(unknown) => Self::Waits(unknown),
            Refusal::Wrong(wrong) => Self::Wrong(wrong),
        }
    }
}

struct Quote {
    target: Target,
    /// The variables of the binders the quote opened, with their levels.
    bound: Vec<(Local<Unknown>, u32)>,
}

/// Writes a value as a term of a scope.
pub(crate) fn quote<'s>(
    check: &mut Ck<'s>,
    value: Value<Unknown>,
    target: Target,
) -> Result<Term, Escape> {
    let mut state = Quote {
        target,
        bound: Vec::new(),
    };
    match target {
        Target::Here => {
            let depth = check.run().builder.depth();
            let term = state.value(check, value);
            if term.is_err() {
                check.run_mut().builder.abandon(depth);
            }
            term
        }
        Target::ScopeOf(unknown) => {
            let builder = &mut check.run_mut().builder;
            let depth = builder.unknown_depth(unknown);
            let detached = builder.detach(depth);
            let term = state.value(check, value);
            let builder = &mut check.run_mut().builder;
            builder.abandon(depth);
            builder.attach(detached);
            term
        }
    }
}

impl Quote {
    fn value<'s>(&mut self, check: &mut Ck<'s>, value: Value<Unknown>) -> Result<Term, Escape> {
        check.nested(|check| self.shape(check, value))
    }

    fn shape<'s>(&mut self, check: &mut Ck<'s>, value: Value<Unknown>) -> Result<Term, Escape> {
        let (shape, value) = check.shape(value)?;
        match shape {
            Shape::Sort(class) => {
                let builder = &mut check.run_mut().builder;
                let site = builder.site();
                Ok(builder.sort(class, site))
            }
            Shape::FunctionType => self.binders(check, value, true),
            Shape::Function => self.binders(check, value, false),
            Shape::Rigid(mentioned, arguments) => {
                let head = self.mention(check, mentioned);
                match arguments {
                    None => Ok(head),
                    Some(arguments) => self.application(check, head, arguments),
                }
            }
            Shape::Local(local) => self.local(check, local),
            Shape::Unknown {
                unknown,
                environment,
            } => self.unknown(check, unknown, environment),
            Shape::Neutral(neutral) => {
                let (depth, bound) = (check.run().builder.depth(), self.bound.len());
                match self.neutral(check, neutral) {
                    Err(Escape::OutOfScope) => {
                        check.run_mut().builder.abandon(depth);
                        self.bound.truncate(bound);
                        match check.unfold(neutral)? {
                            Some(opened) => self.value(check, opened),
                            None => Err(Escape::OutOfScope),
                        }
                    }
                    term => term,
                }
            }
        }
    }

    fn binders<'s>(
        &mut self,
        check: &mut Ck<'s>,
        value: Value<Unknown>,
        is_type: bool,
    ) -> Result<Term, Escape> {
        let mut telescope = check.open(value)?;
        let bound = self.bound.len();
        let mut binders = Vec::with_capacity(telescope.count() as usize);
        for _ in 0..telescope.count() {
            let shape = check.binder_shape(&telescope)?;
            let type_ = check.parameter(&telescope)?;
            let type_ = self.value(check, type_)?;
            let default = match shape.default {
                DefaultShape::Written => Default::Written,
                DefaultShape::Found => Default::Found,
                DefaultShape::Given(default) => Default::Given(self.value(check, default)?),
            };
            let local = check.bind(&mut telescope)?;
            let builder = &mut check.run_mut().builder;
            let variable = builder.bind();
            if let Value::Local(local) = local {
                self.bound.push((local, builder.depth() - 1));
            }
            let name = shape.name.map(|name| builder.name(&name));
            binders.push((
                variable,
                Binder {
                    type_,
                    name,
                    mark: shape.mark,
                    default,
                },
            ));
        }
        let inside = check.result(&telescope)?;
        let inside = self.value(check, inside)?;
        self.bound.truncate(bound);
        let builder = &mut check.run_mut().builder;
        Ok(if is_type {
            builder.function_type(telescope.kind(), &binders, inside)
        } else {
            builder.function(telescope.kind(), &binders, inside)
        })
    }

    fn application<'s>(
        &mut self,
        check: &mut Ck<'s>,
        head: Term,
        arguments: Arguments,
    ) -> Result<Term, Escape> {
        let mut terms = Vec::with_capacity(arguments.count());
        for position in 0..arguments.count() {
            let argument = check.argument_at(arguments, position)?;
            terms.push(self.value(check, argument)?);
        }
        Ok(check.run_mut().builder.application(head, &terms))
    }

    /// The site of a mention read in a reading of a block: as written in
    /// the block in work, and under another block the path of the reading
    /// and the site.
    fn site<'s>(check: &mut Ck<'s>, at: Instance, site: Option<Site>) -> Option<Site> {
        if check.is_root(at) {
            return site;
        }
        let (parent, parent_site) = check.under_mention(at)?;
        let path = Self::site(check, parent, parent_site)?;
        Some(match site {
            Some(site) => check.run_mut().builder.path(path, site),
            None => path,
        })
    }

    fn mention<'s>(&mut self, check: &mut Ck<'s>, mentioned: Mentioned<'s>) -> Term {
        let site = Self::site(check, mentioned.at, mentioned.site);
        let run = check.run_mut();
        let target = match mentioned.block {
            None => Mention::Own(mentioned.member),
            Some(block) => run.import(block, mentioned.member),
        };
        run.builder.mention(target, site)
    }

    fn local<'s>(&mut self, check: &mut Ck<'s>, local: Local<Unknown>) -> Result<Term, Escape> {
        let run = check.run_mut();
        let level = match self.bound.iter().rev().find(|(bound, _)| *bound == local) {
            Some((_, level)) => *level,
            None => {
                let binder = *run.locals.get(&local).ok_or(Escape::OutOfScope)?;
                let record = run.binders[binder as usize];
                let seen = match self.target {
                    Target::Here => record.closed.is_none(),
                    Target::ScopeOf(unknown) => run.sees(unknown, binder),
                };
                if !seen {
                    return Err(Escape::OutOfScope);
                }
                record.level
            }
        };
        Ok(run.builder.at(level))
    }

    fn unknown<'s>(
        &mut self,
        check: &mut Ck<'s>,
        unknown: Unknown,
        environment: Environment,
    ) -> Result<Term, Escape> {
        let run = check.run_mut();
        if environment != run.unknowns[unknown.index()].home {
            return Err(Escape::Waits(unknown));
        }
        match self.target {
            Target::Here if run.open(unknown) => Ok(run.builder.unknown_mention(unknown)),
            Target::Here => Err(Escape::Waits(unknown)),
            Target::ScopeOf(solved) if solved == unknown => Err(Escape::Occurs),
            Target::ScopeOf(solved) if run.within(unknown, solved) => {
                Ok(run.builder.unknown_mention(unknown))
            }
            Target::ScopeOf(solved) if run.within(solved, unknown) => {
                self.restrict(check, unknown, solved)
            }
            Target::ScopeOf(_) => Err(Escape::OutOfScope),
        }
    }

    /// Solves an unknown of a deeper scope to a new one of the scope the
    /// quote writes in, where its type stands there.
    fn restrict<'s>(
        &mut self,
        check: &mut Ck<'s>,
        unknown: Unknown,
        solved: Unknown,
    ) -> Result<Term, Escape> {
        let type_ = check.run().unknowns[unknown.index()].type_;
        quote(check, type_, Target::ScopeOf(solved))?;
        let run = check.run_mut();
        let restricted = run.unknown_beside(solved, type_);
        let depth = run.builder.unknown_depth(unknown);
        let detached = run.builder.detach(depth);
        let solution = run.builder.unknown_mention(restricted);
        run.builder.attach(detached);
        run.solve(unknown, solution);
        Ok(run.builder.unknown_mention(restricted))
    }

    fn neutral<'s>(
        &mut self,
        check: &mut Ck<'s>,
        neutral: Neutral<Unknown>,
    ) -> Result<Term, Escape> {
        let shape = check.neutral(neutral);
        let inner = match shape.of {
            Some(of) => check.nested(|check| self.neutral(check, of))?,
            None => match shape.head {
                HeadShape::Local(local) => self.local(check, local)?,
                HeadShape::Unknown {
                    unknown,
                    environment,
                } => self.unknown(check, unknown, environment)?,
                HeadShape::Definition(mentioned) => self.mention(check, mentioned),
            },
        };
        match shape.elimination {
            None => Ok(inner),
            Some(EliminationShape::Apply(arguments)) => self.application(check, inner, arguments),
            Some(EliminationShape::Match(closure)) => {
                // The variables of a branch are read by no rule here, so
                // their type is not asked: a sort stands for it.
                let placeholder = Value::Sort(None);
                let bound = self.bound.len();
                let variable = |quote: &mut Self, check: &mut Ck<'s>| {
                    let local = check.variable(placeholder);
                    let builder = &mut check.run_mut().builder;
                    let variable = builder.bind();
                    if let Value::Local(local) = local {
                        quote.bound.push((local, builder.depth() - 1));
                    }
                    (local, variable)
                };
                let (local, bound_variable) = variable(self, check);
                let motive = check.motive_at(closure, local)?;
                let motive = self.value(check, motive)?;
                self.bound.truncate(bound);
                let motive = check
                    .run_mut()
                    .builder
                    .branch(&[(bound_variable, None)], motive);
                let mut branches = Vec::new();
                for number in 0..check.branch_count(closure)? {
                    let Some(fields) = check.branch_fields(closure, number)? else {
                        branches.push(None);
                        continue;
                    };
                    let (locals, variables): (Vec<_>, Vec<_>) =
                        (0..fields).map(|_| variable(self, check)).unzip();
                    let body = check.branch_at(closure, number, &locals)?;
                    let body = self.value(check, body)?;
                    self.bound.truncate(bound);
                    let names: Vec<_> = variables.into_iter().map(|bound| (bound, None)).collect();
                    branches.push(Some(check.run_mut().builder.branch(&names, body)));
                }
                Ok(check.run_mut().builder.match_(inner, motive, &branches))
            }
        }
    }
}

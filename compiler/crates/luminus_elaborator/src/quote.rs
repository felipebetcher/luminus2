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
//! A binding in scope is written as its name, and one out of scope as its
//! value. The body of a function, a motive and a branch that are a
//! sequence are read statement by statement and written as a sequence, in
//! a loop, so that a name bound there is written once and mentioned, never
//! replaced by its value at each mention: the quote of a sequence costs
//! its statements.
//!
//! A variable is written by the level of its binder, which the scope
//! keeps. Where the term is for the solution of an unknown, the builder
//! stands at the depth of the unknown's scope and each variable is checked
//! against that scope in O(1) (`elaboration.rs`).
//!
//! Time: O(the size of the value as a tree), and for each variable and
//! each unknown O(1). Space: the term. Nothing costs in the scope.

use luminus_kernel::{
    Arguments, Arm, Body, BodyShape, DefaultShape, EliminationShape, Environment, HeadShape,
    Instance, LiteralShape, Local, Mentioned, Neutral, Refusal, SequenceReader, Shape,
    StatementShape, Value, Wrong,
};
use luminus_terms::{Binder, Bound, Default, Site, Target as Mention, Term, Unknown};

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
pub(crate) struct Renaming {
    /// Each variable of the environment read, with the level of the
    /// binder it stands for.
    pub(crate) naming: Vec<(Local<Unknown>, u32)>,
    /// The variables of the scope that those binders hold at home: the
    /// solution does not mention them, since it would read them as the
    /// others.
    pub(crate) hidden: Vec<Local<Unknown>>,
    /// The environment read; none for that of the scope.
    pub(crate) read: Option<Environment>,
}

struct Quote {
    target: Target,
    hidden: Vec<Local<Unknown>>,
    read: Option<Environment>,
    /// The locals the quote was given names for, then the variables of the
    /// binders the quote opened, with their levels.
    bound: Vec<(Local<Unknown>, u32)>,
    /// How many of `bound` the quote was given.
    naming: usize,
    /// Those of them the term mentions.
    named: Vec<Local<Unknown>>,
    /// A value that waits, and the level of the binder each value that
    /// converts with it is written as: the scrutinee of a `match`, in
    /// its motive.
    abstracted: Option<(Value<Unknown>, u32)>,
}

/// Writes a value as a term of a scope.
pub(crate) fn quote<'s>(
    check: &mut Ck<'s>,
    value: Value<Unknown>,
    target: Target,
) -> Result<Term, Escape> {
    quote_naming(check, value, target, &[], &mut Vec::new())
}

/// Writes a value as a term of a scope, where each of the locals of
/// `naming` is written as the binder at the level beside it: a local that
/// a field of a tuple type being written stands for. `named` is told each
/// such local the term mentions.
pub(crate) fn quote_naming<'s>(
    check: &mut Ck<'s>,
    value: Value<Unknown>,
    target: Target,
    naming: &[(Local<Unknown>, u32)],
    named: &mut Vec<Local<Unknown>>,
) -> Result<Term, Escape> {
    let mut state = Quote {
        target,
        hidden: Vec::new(),
        read: None,
        bound: naming.to_vec(),
        naming: naming.len(),
        named: Vec::new(),
        abstracted: None,
    };
    let term = state.write(check, value);
    named.append(&mut state.named);
    term
}

/// Writes a value as the solution of an unknown that stood in another
/// environment than that of its scope, by the renaming that inverts it.
pub(crate) fn quote_renamed<'s>(
    check: &mut Ck<'s>,
    value: Value<Unknown>,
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
    }
    .write(check, value)
}

/// Writes a type as the motive of a `match`, in the scope as it is now:
/// each value in it that converts with the scrutinee, which waits, is
/// written as the binder of the motive, at `level`
/// (`language/syntax.md`, Refinement). One comparison for each value of
/// the type that waits. The comparison is untyped, so the
/// caller gives a scrutinee whose type has more than one value: one that
/// is a proof would convert with whatever it met.
pub(crate) fn quote_abstracting<'s>(
    check: &mut Ck<'s>,
    type_: Value<Unknown>,
    scrutinee: Value<Unknown>,
    level: u32,
) -> Result<Term, Escape> {
    Quote {
        target: Target::Here,
        hidden: Vec::new(),
        read: None,
        bound: Vec::new(),
        naming: 0,
        named: Vec::new(),
        abstracted: Some((scrutinee, level)),
    }
    .write(check, type_)
}

impl Quote {
    /// Writes a value in the scope of the quote, and leaves the builder
    /// at the depth it stood at.
    fn write<'s>(&mut self, check: &mut Ck<'s>, value: Value<Unknown>) -> Result<Term, Escape> {
        match self.target {
            Target::Here => {
                let depth = check.run().builder.depth();
                let term = self.value(check, value);
                if term.is_err() {
                    check.run_mut().builder.abandon(depth);
                }
                term
            }
            Target::ScopeOf(unknown) => {
                let builder = &mut check.run_mut().builder;
                let depth = builder.unknown_depth(unknown);
                let detached = builder.detach(depth);
                let term = self.value(check, value);
                let builder = &mut check.run_mut().builder;
                builder.abandon(depth);
                builder.attach(detached);
                term
            }
        }
    }

    fn value<'s>(&mut self, check: &mut Ck<'s>, value: Value<Unknown>) -> Result<Term, Escape> {
        if let Some((scrutinee, level)) = self.abstracted {
            let forced = check.force(value)?;
            // Conversion asks no type, and a proof converts with any
            // value it is compared with: a value that is one of a type
            // of one value is no occurrence of the scrutinee.
            if matches!(forced, Value::Neutral(_) | Value::Local(_))
                && !check.single(forced)?
                && check.converts_as_it_stands(forced, scrutinee)?
            {
                return Ok(check.run_mut().builder.at(level));
            }
        }
        check.nested(|check| self.shape(check, value))
    }

    fn shape<'s>(&mut self, check: &mut Ck<'s>, value: Value<Unknown>) -> Result<Term, Escape> {
        let (shape, value) = check.shape(value)?;
        match shape {
            Shape::Sort(class, level) => {
                // A sort at one level is written at that level: the site
                // of the sort where it is of the block in work, its path
                // where it is read under a mention. A sort at a `max`
                // gets a new site, and the rule of its place says what
                // the new level is above.
                let written = check
                    .one_level(level)
                    .and_then(|level| check.level_sites(level));
                let run = check.run_mut();
                let site = match written.as_deref() {
                    Some([first, rest @ ..]) => rest
                        .iter()
                        .fold(*first, |parent, inner| run.builder.path(parent, *inner)),
                    _ => run.site(),
                };
                Ok(run.builder.sort(class, site))
            }
            Shape::FunctionType => self.binders(check, value, Binders::FunctionType),
            Shape::Function => self.binders(check, value, Binders::Function),
            Shape::TupleType => self.binders(check, value, Binders::TupleType),
            Shape::Tuple(fields) => {
                let terms = self.arguments(check, fields)?;
                Ok(check.run_mut().builder.tuple(&terms))
            }
            // A number is one node whatever its size, and a list is
            // written in a loop over its values.
            Shape::Literal(literal) => match check.literal(literal) {
                LiteralShape::Natural { of, words } => {
                    let type_ = self.value(check, of)?;
                    Ok(check.run_mut().builder.number(type_, false, &words))
                }
                LiteralShape::Offset { of, by, rest } => {
                    let type_ = self.value(check, of)?;
                    let rest = self.value(check, rest)?;
                    Ok(check.run_mut().builder.offset(type_, &by, rest))
                }
                LiteralShape::Word {
                    of,
                    negative,
                    words,
                } => {
                    let type_ = self.value(check, of)?;
                    Ok(check.run_mut().builder.number(type_, negative, &words))
                }
                LiteralShape::List { of, items } => {
                    let type_ = self.value(check, of)?;
                    let terms = self.arguments(check, items)?;
                    Ok(check.run_mut().builder.list(type_, &terms))
                }
            },
            Shape::Rigid(mentioned, arguments) => {
                let head = self.mention(check, mentioned);
                match arguments {
                    None => Ok(head),
                    Some(arguments) => self.application(check, head, arguments),
                }
            }
            Shape::Local(local) => match self.local(check, local) {
                Err(Escape::OutOfScope) => match check.local_value(local) {
                    Some(bound_to) => self.value(check, bound_to),
                    None => Err(Escape::OutOfScope),
                },
                term => term,
            },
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
        of: Binders,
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
        let inside = match of {
            Binders::FunctionType => {
                let result = check.result(&telescope)?;
                Some(self.value(check, result)?)
            }
            Binders::Function => {
                let body = check.body(&telescope)?;
                Some(self.body(check, body)?)
            }
            Binders::TupleType => None,
        };
        self.bound.truncate(bound);
        // A kind that waits is written back as the unknown it waits as.
        let kind = check.kind_written(&telescope)?;
        let builder = &mut check.run_mut().builder;
        Ok(match (of, inside) {
            (Binders::FunctionType, Some(result)) => builder.function_type(kind, &binders, result),
            (Binders::Function, Some(body)) => builder.function(kind, &binders, body),
            _ => builder.tuple_type(&binders),
        })
    }

    /// A body: its value, or where it is a sequence its statements in a
    /// loop, each name a binder of the sequence written, then its result.
    fn body<'s>(&mut self, check: &mut Ck<'s>, body: Body) -> Result<Term, Escape> {
        match check.read_body(body)? {
            BodyShape::Value(value) => self.value(check, value),
            BodyShape::Sequence(reader) => self.sequence(check, reader),
        }
    }

    /// A new variable for a name of a branch, bound in the builder. The
    /// variables of a branch are read by no rule here, so their type is
    /// not asked: a sort stands for it.
    fn variable(&mut self, check: &mut Ck<'_>) -> (Value<Unknown>, luminus_terms::Variable) {
        let local = check.variable(Value::sort(None));
        let builder = &mut check.run_mut().builder;
        let variable = builder.bind();
        if let Value::Local(local) = local {
            self.bound.push((local, builder.depth() - 1));
        }
        (local, variable)
    }

    /// The hypotheses of a branch, bound in the builder after its
    /// fields: the type of each, written under the names before it.
    fn hypotheses(
        &mut self,
        check: &mut Ck<'_>,
        hypotheses: &[Value<Unknown>],
        names: &mut Vec<(luminus_terms::Variable, Option<luminus_terms::Name>)>,
    ) -> Result<Vec<Term>, Escape> {
        let mut types = Vec::with_capacity(hypotheses.len());
        for hypothesis in hypotheses {
            let Value::Local(local) = *hypothesis else {
                return Err(luminus_kernel::Wrong::Malformed.into());
            };
            let type_ = check.local_type(local);
            types.push(self.value(check, type_)?);
            let builder = &mut check.run_mut().builder;
            names.push((builder.bind(), None));
            self.bound.push((local, builder.depth() - 1));
        }
        Ok(types)
    }

    /// The statements of a sequence from where its reader stands, in a
    /// loop, then its result.
    fn sequence<'s>(
        &mut self,
        check: &mut Ck<'s>,
        mut reader: SequenceReader,
    ) -> Result<Term, Escape> {
        let bound = self.bound.len();
        let (mut statements, mut names) = (Vec::new(), Vec::new());
        let mut other = None;
        while let Some(statement) = check.next_statement(&mut reader)? {
            let (written, bindings) = match statement {
                StatementShape::Bind {
                    name,
                    mark,
                    type_,
                    value,
                    binding,
                } => {
                    let type_ = self.value(check, type_)?;
                    let value = self.value(check, value)?;
                    let written = Bound::Bind { type_, mark, value };
                    (written, vec![(name, binding)])
                }
                StatementShape::Open {
                    value,
                    names,
                    bindings,
                } => {
                    let value = self.value(check, value)?;
                    let count = bindings.len() as u32;
                    let written = Bound::Open { value, count };
                    (written, names.into_iter().zip(bindings).collect())
                }
                StatementShape::Take {
                    value,
                    constructor,
                    names: taken_names,
                    bindings,
                    hypotheses,
                    others,
                    default,
                    arms,
                } => {
                    let value = self.value(check, value)?;
                    let inside = self.bound.len();
                    let mut written = Vec::with_capacity(others.len());
                    for (number, fields) in others {
                        let (locals, variables): (Vec<_>, Vec<_>) =
                            (0..fields).map(|_| self.variable(check)).unzip();
                        let (body, stated) =
                            check.other_branch(&arms, Arm::Constructor(number), &locals)?;
                        let mut bound: Vec<_> =
                            variables.into_iter().map(|bound| (bound, None)).collect();
                        let types = self.hypotheses(check, &stated, &mut bound)?;
                        let body = check.nested(|check| self.body(check, body))?;
                        self.bound.truncate(inside);
                        let branch = check.run_mut().builder.branch_with(&bound, &types, body);
                        written.push((number, branch));
                    }
                    let default = match default {
                        true => {
                            let (body, _) = check.other_branch(&arms, Arm::Default, &[])?;
                            let body = check.nested(|check| self.body(check, body))?;
                            Some(check.run_mut().builder.branch(&[], body))
                        }
                        false => None,
                    };
                    // The type of a hypothesis stands under the fields:
                    // the names of this statement are bound here.
                    let fields = bindings.len() - hypotheses;
                    let builder = &mut check.run_mut().builder;
                    for (name, binding) in taken_names.iter().zip(&bindings).take(fields) {
                        let variable = builder.bind();
                        if let Value::Local(local) = *binding {
                            self.bound.push((local, builder.depth() - 1));
                        }
                        names.push((variable, name.as_ref().map(|name| builder.name(name))));
                    }
                    let types = self.hypotheses(check, &bindings[fields..], &mut names)?;
                    statements.push(Bound::Take {
                        value,
                        constructor,
                        count: bindings.len() as u32,
                        hypotheses: types,
                        others: written,
                        default,
                    });
                    continue;
                }
                StatementShape::Fields => continue,
                StatementShape::Other(body) => {
                    other = Some(body);
                    break;
                }
            };
            statements.push(written);
            let builder = &mut check.run_mut().builder;
            for (name, binding) in bindings {
                let variable = builder.bind();
                if let Value::Local(local) = binding {
                    self.bound.push((local, builder.depth() - 1));
                }
                names.push((variable, name.map(|name| builder.name(&name))));
            }
        }
        let result = match other {
            Some(other) => other,
            None => check.sequence_result(&reader)?,
        };
        let result = check.nested(|check| self.body(check, result))?;
        self.bound.truncate(bound);
        if statements.is_empty() {
            return Ok(result);
        }
        Ok(check
            .run_mut()
            .builder
            .sequence(&statements, &names, result))
    }

    fn arguments<'s>(
        &mut self,
        check: &mut Ck<'s>,
        arguments: Arguments,
    ) -> Result<Vec<Term>, Escape> {
        let mut terms = Vec::with_capacity(arguments.count());
        for position in 0..arguments.count() {
            let argument = check.argument_at(arguments, position)?;
            terms.push(self.value(check, argument)?);
        }
        Ok(terms)
    }

    fn application<'s>(
        &mut self,
        check: &mut Ck<'s>,
        head: Term,
        arguments: Arguments,
    ) -> Result<Term, Escape> {
        let terms = self.arguments(check, arguments)?;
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
        // One level for each mention the reading stands under.
        let path = check
            .nested(|check| Ok::<_, luminus_kernel::Wrong>(Self::site(check, parent, parent_site)))
            .ok()??;
        Some(match site {
            Some(site) => check.run_mut().builder.path(path, site),
            None => path,
        })
    }

    fn mention<'s>(&mut self, check: &mut Ck<'s>, mentioned: Mentioned<'s>) -> Term {
        // A mention with no site stands at the levels of its reading
        // where it is of the block read, and reads no level otherwise.
        let own = mentioned
            .block
            .is_some_and(|block| check.reads(mentioned.at, block));
        let site = if mentioned.site.is_some() || own {
            Self::site(check, mentioned.at, mentioned.site)
        } else {
            None
        };
        let run = check.run_mut();
        let target = match mentioned.block {
            None => Mention::Own(mentioned.member),
            Some(block) => run.import(block, mentioned.member),
        };
        run.builder.mention(target, site)
    }

    fn local<'s>(&mut self, check: &mut Ck<'s>, local: Local<Unknown>) -> Result<Term, Escape> {
        let run = check.run_mut();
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
            // Read where the solution is read, an unknown of the scope
            // the solution is written in is itself there.
            return match self.target {
                Target::ScopeOf(solved)
                    if self.read == Some(environment)
                        && solved != unknown
                        && run.within(unknown, solved)
                        && run.within(solved, unknown) =>
                {
                    Ok(run.builder.unknown_mention(unknown))
                }
                _ => Err(Escape::Waits(unknown)),
            };
        }
        if self.read.is_some() {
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
                HeadShape::Member(member) => self.value(check, member)?,
                HeadShape::Cast {
                    from,
                    to,
                    value,
                    proof,
                } => {
                    // A cast a rule made on the way holds no proof: no
                    // term says it.
                    let proof = proof.ok_or(Escape::OutOfScope)?;
                    let mut part =
                        |check: &mut Ck<'s>, value| check.nested(|check| self.value(check, value));
                    let (from, to) = (part(check, from)?, part(check, to)?);
                    let (proof, value) = (part(check, proof)?, part(check, value)?);
                    check.run_mut().builder.cast(from, to, proof, value)
                }
                HeadShape::Ap {
                    family,
                    left,
                    right,
                    proof,
                } => {
                    let mut part =
                        |check: &mut Ck<'s>, value| check.nested(|check| self.value(check, value));
                    let (family, left) = (part(check, family)?, part(check, left)?);
                    let (right, proof) = (part(check, right)?, part(check, proof)?);
                    check.run_mut().builder.ap(family, left, right, proof)
                }
            },
        };
        match shape.elimination {
            None => Ok(inner),
            Some(EliminationShape::Apply(arguments)) => self.application(check, inner, arguments),
            Some(EliminationShape::Project(field)) => {
                Ok(check.run_mut().builder.projection(inner, field))
            }
            Some(EliminationShape::Match(closure)) => {
                let bound = self.bound.len();
                let (local, bound_variable) = self.variable(check);
                let (motive, _) = check.branch_body(closure, Arm::Motive, &[local])?;
                let motive = self.body(check, motive)?;
                self.bound.truncate(bound);
                let motive = check
                    .run_mut()
                    .builder
                    .branch(&[(bound_variable, None)], motive);
                let (written, default) = check.branches(closure)?;
                let mut branches = Vec::with_capacity(written.len());
                for (number, fields) in written {
                    let (locals, variables): (Vec<_>, Vec<_>) =
                        (0..fields).map(|_| self.variable(check)).unzip();
                    let (body, stated) =
                        check.branch_body(closure, Arm::Constructor(number), &locals)?;
                    let mut names: Vec<_> =
                        variables.into_iter().map(|bound| (bound, None)).collect();
                    let types = self.hypotheses(check, &stated, &mut names)?;
                    let body = self.body(check, body)?;
                    self.bound.truncate(bound);
                    let branch = check.run_mut().builder.branch_with(&names, &types, body);
                    branches.push((number, branch));
                }
                let default = match default {
                    true => {
                        let (body, _) = check.branch_body(closure, Arm::Default, &[])?;
                        let body = self.body(check, body)?;
                        Some(check.run_mut().builder.branch(&[], body))
                    }
                    false => None,
                };
                let respects = match check.holds_respects(closure) {
                    true => {
                        let (locals, variables): (Vec<_>, Vec<_>) =
                            (0..3).map(|_| self.variable(check)).unzip();
                        let (proof, _) = check.branch_body(closure, Arm::Respects, &locals)?;
                        let proof = self.body(check, proof)?;
                        self.bound.truncate(bound);
                        let names: Vec<_> =
                            variables.into_iter().map(|bound| (bound, None)).collect();
                        Some(check.run_mut().builder.branch(&names, proof))
                    }
                    false => None,
                };
                Ok(check
                    .run_mut()
                    .builder
                    .match_respecting(inner, motive, &branches, default, respects))
            }
            // The statement stands for the neutral: its value is written
            // by the reader, which reads it where the sequence stopped.
            Some(EliminationShape::Take(closure, cursor)) => {
                let reader = check.stopped_sequence(closure, cursor)?;
                self.sequence(check, reader)
            }
        }
    }
}

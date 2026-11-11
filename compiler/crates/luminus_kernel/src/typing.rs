//! Typing: the rules, and the type of a finished term.
//!
//! A rule is a method that owns the order of its steps and its checks, and
//! takes each part it types from whoever drives it, as a function: the
//! type of an argument, of a binder, of a branch. So a rule is written
//! once and has two drivers. The kernel's, `infer` and `check` below,
//! walks a finished term. An elaborator's walks the source, and writes the
//! term as each part is typed. The rules are `is_sort`, `call`,
//! `function`, `function_type` and `eliminate`, and the rules of a
//! declaration in `admit.rs`.
//!
//! A telescope is the binders of a function type taken one at a time: the
//! type of the next binder, under the values given for those before it,
//! then the result. Every rule that meets a function type goes through it.
//!
//! A function is checked against a function type and never inferred, since
//! the type of its body is a value and no term: a function stands where a
//! function type is expected, which is where the language lets one be
//! written.
//!
//! Time: for the kernel's driver, one visit for each term and environment,
//! through the memo of types, a closed term counting once whatever its
//! environment (Rocq keys its typing cache the same way,
//! `kernel/hConstr.ml`), plus the conversions the rules ask. Space: one
//! entry for each visit. A rule itself is O(1) for each part it is given.

use luminus_terms::{Binder, Branch, Class, Default, Form, Kind, Read, Site, Target, Term};

use crate::check::Check;
use crate::run::{Conversion, Part, Refusal, Run, Wrong};
use crate::value::{Arguments, Closure, Environment, Frame, Global, RigidNode, Value};

/// The binders of a function type, or of a function, some given.
#[derive(Clone, Copy, Debug)]
pub struct Telescope {
    closure: Closure,
    kind: Kind,
    frame: Frame,
    given: u32,
    count: u32,
}

impl Telescope {
    /// How many binders there are.
    #[must_use]
    pub fn count(&self) -> u32 {
        self.count
    }

    /// How many binders have a value.
    #[must_use]
    pub fn given(&self) -> u32 {
        self.given
    }

    #[must_use]
    pub fn kind(&self) -> Kind {
        self.kind
    }

    pub(crate) fn closure(&self) -> Closure {
        self.closure
    }
}

/// The type of a binder's type, and the binder's type.
type SortAndType<U> = (Value<U>, Value<U>);

type Rule<'s, T, R> = Result<T, Refusal<<R as Run<'s>>::Unknown>>;

/// A refusal of a rule, as the error of whoever drives it.
fn refusal<U, E: From<Refusal<U>>>(wrong: Wrong) -> E {
    Refusal::Wrong(wrong).into()
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// The value with definitions opened until its head is none.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn weak_head(&mut self, value: Value<R::Unknown>) -> Result<Value<R::Unknown>, Wrong> {
        self.state.weak_head(&self.run, value)
    }

    /// Why a value is not what a rule asks: it waits on the unknown at its
    /// head, or it is wrong.
    pub(crate) fn refuse(&self, value: Value<R::Unknown>, wrong: Wrong) -> Refusal<R::Unknown> {
        match self.state.flexible(value) {
            Some(unknown) => Refusal::Stuck(unknown),
            None => Refusal::Wrong(wrong),
        }
    }

    /// The telescope of a function type, with no binder given.
    ///
    /// # Errors
    ///
    /// `NotAFunction` where the type is no function type, and where it
    /// waits on an unknown, that unknown.
    pub fn telescope(&mut self, type_: Value<R::Unknown>) -> Rule<'s, Telescope, R> {
        self.telescope_or(type_, Wrong::NotAFunction)
    }

    fn telescope_or(&mut self, type_: Value<R::Unknown>, wrong: Wrong) -> Rule<'s, Telescope, R> {
        match self.weak_head(type_)? {
            Value::FunctionType(closure) => Ok(self.telescope_of(closure)?),
            other => Err(self.refuse(other, wrong)),
        }
    }

    pub(crate) fn telescope_of(&mut self, closure: Closure) -> Result<Telescope, Wrong> {
        let node = self.state.region.closures[closure.0];
        let (kind, count, _) = self.state.shape(&self.run, node)?;
        Ok(Telescope {
            closure,
            kind,
            frame: self.state.region.frame(node.environment, count),
            given: 0,
            count: count as u32,
        })
    }

    pub(crate) fn next_binder(&self, telescope: &Telescope) -> Result<Binder, Wrong> {
        let node = self.state.region.closures[telescope.closure.0];
        self.state
            .binder(&self.run, node, telescope.given as usize)
            .map_err(|_| Wrong::ArgumentCount)
    }

    pub(crate) fn inside(telescope: &Telescope) -> Environment {
        Environment {
            frame: Some(telescope.frame),
            visible: telescope.given,
        }
    }

    /// The type of the next binder, under the values given so far.
    ///
    /// # Errors
    ///
    /// `ArgumentCount` where every binder has a value.
    pub fn parameter(&mut self, telescope: &Telescope) -> Result<Value<R::Unknown>, Wrong> {
        let binder = self.next_binder(telescope)?;
        let instance = self.state.region.closures[telescope.closure.0].instance;
        self.state
            .evaluate(&self.run, instance, binder.type_, Self::inside(telescope))
    }

    /// Gives the next binder its value.
    ///
    /// # Errors
    ///
    /// `ArgumentCount` where every binder has a value.
    pub fn give(
        &mut self,
        telescope: &mut Telescope,
        value: Value<R::Unknown>,
    ) -> Result<(), Wrong> {
        if telescope.given == telescope.count {
            return Err(Wrong::ArgumentCount);
        }
        let start = self.state.region.frames[telescope.frame.0].start;
        self.state.region.give(start + telescope.given, value);
        telescope.given += 1;
        Ok(())
    }

    /// Gives the next binder a new variable of its type.
    ///
    /// # Errors
    ///
    /// `ArgumentCount` where every binder has a value.
    pub fn bind(&mut self, telescope: &mut Telescope) -> Result<Value<R::Unknown>, Wrong> {
        let type_ = self.parameter(telescope)?;
        let local = self.state.region.local(type_);
        self.give(telescope, local)?;
        Ok(local)
    }

    /// The result type, or the body of a function, once every binder has a
    /// value.
    ///
    /// # Errors
    ///
    /// `ArgumentCount` where a binder has none.
    pub fn result(&mut self, telescope: &Telescope) -> Result<Value<R::Unknown>, Wrong> {
        if telescope.given != telescope.count {
            return Err(Wrong::ArgumentCount);
        }
        let node = self.state.region.closures[telescope.closure.0];
        let (_, _, result) = self.state.shape(&self.run, node)?;
        self.state
            .evaluate(&self.run, node.instance, result, Self::inside(telescope))
    }

    /// Refuses unless a type found converts with the type expected.
    ///
    /// # Errors
    ///
    /// `Mismatch`, and the unknown the comparison waits on.
    pub fn fits(
        &mut self,
        found: Value<R::Unknown>,
        expected: Value<R::Unknown>,
    ) -> Rule<'s, (), R> {
        match self.convert(found, expected)? {
            Conversion::Equal => Ok(()),
            Conversion::Different => Err(Wrong::Mismatch.into()),
            Conversion::Stuck(unknown) => Err(Refusal::Stuck(unknown)),
        }
    }

    /// The rule of a type: the type of what stands as a type is a sort.
    ///
    /// # Errors
    ///
    /// `NotAType`, and the unknown the type waits on.
    pub fn is_sort(&mut self, type_: Value<R::Unknown>) -> Rule<'s, (), R> {
        match self.weak_head(type_)? {
            Value::Sort(_) => Ok(()),
            other => Err(self.refuse(other, Wrong::NotAType)),
        }
    }

    /// The type of a mention of a member at a site of the block in work.
    ///
    /// # Errors
    ///
    /// `Undeclared` where the member has no type yet.
    pub fn mention_type(
        &mut self,
        target: Target,
        site: Option<Site>,
    ) -> Result<Value<R::Unknown>, Wrong> {
        let root = self.state.root;
        let global = self.state.resolve(&self.run, root, target);
        self.state.declared_type(&self.run, global, root, site)
    }

    /// The rule of a call: the type of the function is a function type of
    /// `count` binders, each argument has the type of its binder under the
    /// arguments before it, and the call has the result type under them
    /// all. `argument` is given a position and the type expected there,
    /// and answers the value of the argument once it has that type.
    ///
    /// # Errors
    ///
    /// `NotAFunction`, `ArgumentCount`, the unknown the function type
    /// waits on, and what `argument` refuses.
    pub fn call<E: From<Refusal<R::Unknown>>>(
        &mut self,
        function_type: Value<R::Unknown>,
        count: usize,
        mut argument: impl FnMut(&mut Self, usize, Value<R::Unknown>) -> Result<Value<R::Unknown>, E>,
    ) -> Result<Value<R::Unknown>, E> {
        let mut telescope = self.telescope(function_type)?;
        if telescope.count as usize != count {
            return Err(refusal(Wrong::ArgumentCount));
        }
        for position in 0..count {
            let expected = self.parameter(&telescope).map_err(refusal)?;
            let value = argument(self, position, expected)?;
            self.give(&mut telescope, value).map_err(refusal)?;
        }
        self.result(&telescope).map_err(refusal)
    }

    /// The rule of a function type: each binder's type is a type, under
    /// variables for the binders before it, and so is the result under
    /// them all. `binder` is given a position and the environment of the
    /// binders before it, and answers the type of the binder's type and
    /// the binder's type; `bound` is told the variable made for a binder;
    /// `result` answers the type of the result.
    ///
    /// # Errors
    ///
    /// `NotAType`, the unknown a type waits on, and what the parts refuse.
    pub fn function_type<E: From<Refusal<R::Unknown>>>(
        &mut self,
        environment: Environment,
        count: usize,
        mut binder: impl FnMut(
            &mut Self,
            usize,
            Environment,
        ) -> Result<(Value<R::Unknown>, Value<R::Unknown>), E>,
        mut bound: impl FnMut(&mut Self, usize, Value<R::Unknown>),
        result: impl FnOnce(&mut Self, Environment) -> Result<Value<R::Unknown>, E>,
    ) -> Result<Value<R::Unknown>, E> {
        let frame = self.state.region.frame(environment, count);
        let start = self.state.region.frames[frame.0].start;
        let inside = |visible: usize| Environment {
            frame: Some(frame),
            visible: visible as u32,
        };
        for position in 0..count {
            let (sort, type_) = binder(self, position, inside(position))?;
            self.is_sort(sort)?;
            let local = self.state.region.local(type_);
            self.state.region.give(start + position as u32, local);
            bound(self, position, local);
        }
        let sort = result(self, inside(count))?;
        self.is_sort(sort)?;
        Ok(Value::Sort(None))
    }

    /// The rule of a function: the type expected is a function type of its
    /// kind and of `count` binders; each binder has the mark and the type
    /// of the binder of that type, under one variable for both; the body
    /// has the result type under them all. `binder` is given a position,
    /// the environment of the binders before it, the mark and the type
    /// expected and the variable, and answers the mark and the type of the binder;
    /// `body` is given the environment of the binders and the result type.
    ///
    /// # Errors
    ///
    /// `FunctionUnexpected`, `Kind`, `BinderCount`, `Mark`, `Mismatch`,
    /// the unknown a comparison waits on, and what the parts refuse.
    pub fn function<T, E: From<Refusal<R::Unknown>>>(
        &mut self,
        expected: Value<R::Unknown>,
        kind: Kind,
        count: usize,
        environment: Environment,
        mut binder: impl FnMut(
            &mut Self,
            usize,
            Environment,
            Option<Class>,
            Value<R::Unknown>,
            Value<R::Unknown>,
        ) -> Result<(Option<Class>, Value<R::Unknown>), E>,
        body: impl FnOnce(&mut Self, Environment, Value<R::Unknown>) -> Result<T, E>,
    ) -> Result<T, E> {
        let mut telescope = self.telescope_or(expected, Wrong::FunctionUnexpected)?;
        if telescope.kind != kind {
            return Err(refusal(Wrong::Kind));
        }
        if telescope.count as usize != count {
            return Err(refusal(Wrong::BinderCount));
        }
        let frame = self.state.region.frame(environment, count);
        let start = self.state.region.frames[frame.0].start;
        let inside = |visible: usize| Environment {
            frame: Some(frame),
            visible: visible as u32,
        };
        for position in 0..count {
            let mark = self.next_binder(&telescope).map_err(refusal)?.mark;
            let expected = self.parameter(&telescope).map_err(refusal)?;
            let local = self.state.region.local(expected);
            self.give(&mut telescope, local).map_err(refusal)?;
            let (found_mark, found) =
                binder(self, position, inside(position), mark, expected, local)?;
            if found_mark != mark {
                return Err(refusal(Wrong::Mark));
            }
            self.fits(found, expected)?;
            self.state.region.give(start + position as u32, local);
        }
        let result = self.result(&telescope).map_err(refusal)?;
        body(self, inside(count), result)
    }

    /// The rule of a `match`: the type of the scrutinee is a `type` with
    /// one branch for each constructor; the motive is a type under a
    /// variable of that type; each branch has the motive at its
    /// constructor over variables for the fields; the `match` has the
    /// motive at the scrutinee. `motive_sort` is given the environment
    /// with the variable and the variable, and answers the type of the
    /// motive; `motive` answers the motive at a value; `fields` is given
    /// the number of a constructor and its binders, those of the type's
    /// parameters given, and answers how many fields its branch binds;
    /// `branch` is given the number, the environment with the fields, the
    /// fields and the type expected of the branch.
    ///
    /// # Errors
    ///
    /// `NotAnInductive`, `BranchCount`, `FieldCount`, `NotAType`, the
    /// unknown a type waits on, and what the parts refuse.
    #[expect(clippy::too_many_arguments, reason = "a `match` has that many parts")]
    pub fn eliminate<E: From<Refusal<R::Unknown>>>(
        &mut self,
        scrutinee_type: Value<R::Unknown>,
        scrutinee: Value<R::Unknown>,
        environment: Environment,
        branches: usize,
        motive_sort: impl FnOnce(
            &mut Self,
            Environment,
            Value<R::Unknown>,
        ) -> Result<Value<R::Unknown>, E>,
        mut motive: impl FnMut(&mut Self, Value<R::Unknown>) -> Result<Value<R::Unknown>, E>,
        mut fields: impl FnMut(&mut Self, usize, Option<&Telescope>) -> Result<usize, E>,
        mut branch: impl FnMut(
            &mut Self,
            usize,
            Environment,
            &[Value<R::Unknown>],
            Value<R::Unknown>,
        ) -> Result<(), E>,
    ) -> Result<Value<R::Unknown>, E> {
        let former = match self.weak_head(scrutinee_type).map_err(refusal)? {
            Value::Rigid(rigid) => self.state.region.rigids[rigid.0],
            other => return Err(self.refuse(other, Wrong::NotAnInductive).into()),
        };
        let Some(luminus_terms::Declaration::Former { .. }) =
            self.state.declaration(&self.run, former.global, Part::Kind)
        else {
            return Err(refusal(Wrong::NotAnInductive));
        };
        let constructors = self.state.constructors(&self.run, former.global);
        if constructors.len() != branches {
            return Err(refusal(Wrong::BranchCount));
        }

        let variable = self.state.region.local(scrutinee_type);
        let frame = self.state.region.frame(environment, 1);
        let start = self.state.region.frames[frame.0].start;
        self.state.region.give(start, variable);
        let with_variable = Environment {
            frame: Some(frame),
            visible: 1,
        };
        let sort = motive_sort(self, with_variable, variable)?;
        self.is_sort(sort)?;

        for (number, constructor) in constructors.into_iter().enumerate() {
            let global = Global {
                source: former.global.source,
                member: constructor,
            };
            let (constructed, inside, bound) =
                self.constructed(former, global, environment, |check, telescope| {
                    fields(check, number, telescope)
                })?;
            let expected = motive(self, constructed)?;
            branch(self, number, inside, &bound, expected)?;
        }
        motive(self, scrutinee)
    }

    /// A constructor of the type of a scrutinee over new variables for its
    /// fields, the environment of its branch, which is the variables
    /// inside the environment of the `match`, and the variables.
    #[expect(
        clippy::type_complexity,
        reason = "the three things a branch is checked with"
    )]
    fn constructed<E: From<Refusal<R::Unknown>>>(
        &mut self,
        former: RigidNode,
        constructor: Global,
        environment: Environment,
        fields: impl FnOnce(&mut Self, Option<&Telescope>) -> Result<usize, E>,
    ) -> Result<(Value<R::Unknown>, Environment, Vec<Value<R::Unknown>>), E> {
        let parameters = former.arguments.unwrap_or(Arguments::NONE);
        let declared = self
            .state
            .declared_type(&self.run, constructor, former.at, former.site)
            .map_err(refusal)?;
        let mut telescope = match self.weak_head(declared).map_err(refusal)? {
            Value::FunctionType(closure) => Some(self.telescope_of(closure).map_err(refusal)?),
            _ => None,
        };
        if let Some(telescope) = &mut telescope {
            for position in 0..parameters.count {
                let value = self.state.region.value(parameters.start + position);
                let value = value.ok_or(Wrong::Malformed).map_err(refusal)?;
                self.give(telescope, value)
                    .map_err(|_| refusal(Wrong::FieldCount))?;
            }
        }
        let fields = fields(self, telescope.as_ref())?;
        let count = parameters.count as usize + fields;
        let given = self.state.region.reserve(count);
        let inside = Environment {
            frame: Some(
                self.state
                    .region
                    .frame_over(environment, given.start + parameters.count),
            ),
            visible: fields as u32,
        };
        let mut bound = Vec::with_capacity(fields);
        let arguments = match &mut telescope {
            Some(telescope) => {
                if telescope.count as usize != count {
                    return Err(refusal(Wrong::FieldCount));
                }
                for position in 0..given.count {
                    let value = if position < parameters.count {
                        let value = self.state.region.value(parameters.start + position);
                        value.ok_or(Wrong::Malformed).map_err(refusal)?
                    } else {
                        let variable = self.bind(telescope).map_err(refusal)?;
                        bound.push(variable);
                        variable
                    };
                    self.state.region.give(given.start + position, value);
                }
                Some(given)
            }
            None if count == 0 => None,
            None => return Err(refusal(Wrong::FieldCount)),
        };
        let constructed = self.state.region.rigid(RigidNode {
            global: constructor,
            arguments,
            ..former
        });
        Ok((constructed, inside, bound))
    }

    /// The type of a term of the block in work, in an environment whose
    /// values are variables.
    ///
    /// # Errors
    ///
    /// What the rules refuse, and the unknown a rule waits on.
    pub fn infer(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Rule<'s, Value<R::Unknown>, R> {
        let closed = self.run.root().free_range(term) == 0;
        let key = (
            term,
            if closed {
                Environment::EMPTY
            } else {
                environment
            },
        );
        if let Some(type_) = self.state.region.types.get(key) {
            return Ok(type_);
        }
        let type_ = self.nested(|check| check.infer_form(term, environment))?;
        self.state.region.types.insert(key, type_);
        Ok(type_)
    }

    fn infer_form(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Rule<'s, Value<R::Unknown>, R> {
        let root = self.state.root;
        match self.run.root().form(term) {
            Form::Variable(index) => match self.state.lookup(environment, index)? {
                Value::Local(local) => Ok(self.state.region.locals[local.0].type_),
                _ => Err(Wrong::Malformed.into()),
            },
            Form::Mention(target, site) => Ok(self.mention_type(target, site)?),
            Form::Sort(..) => Ok(Value::Sort(None)),
            // A finished term holds no unknown.
            Form::Unknown { .. } => Err(Wrong::Malformed.into()),
            Form::Function { .. } => Err(Wrong::FunctionUnexpected.into()),
            Form::FunctionType {
                binders, result, ..
            } => {
                let binders: Vec<Binder> = (0..binders.len()).map(|at| binders.get(at)).collect();
                self.function_type(
                    environment,
                    binders.len(),
                    |check, position, inside| check.binder(binders[position], inside),
                    |_, _, _| {},
                    |check, inside| check.infer(result, inside),
                )
            }
            Form::Application {
                function,
                arguments,
            } => {
                let arguments: Vec<Term> = arguments.iter().collect();
                let function_type = self.infer(function, environment)?;
                self.call(
                    function_type,
                    arguments.len(),
                    |check, position, expected| {
                        let argument = arguments[position];
                        check.check(argument, environment, expected)?;
                        Ok(check
                            .state
                            .argument(&check.run, root, argument, environment)?)
                    },
                )
            }
            Form::Match {
                scrutinee,
                motive,
                branches,
            } => {
                let branches: Vec<Option<Branch>> =
                    (0..branches.len()).map(|at| branches.get(at)).collect();
                let motive = self.run.root().branch_form(motive);
                if motive.names.len() != 1 {
                    return Err(Wrong::BinderCount.into());
                }
                let motive = motive.body;
                let scrutinee_type = self.infer(scrutinee, environment)?;
                let value = self
                    .state
                    .argument(&self.run, root, scrutinee, environment)?;
                let branch = |check: &Self, number: usize| {
                    let branch = branches[number].ok_or(Wrong::MissingBranch)?;
                    let form = check.run.root().branch_form(branch);
                    Ok::<_, Wrong>((form.names.len(), form.body))
                };
                self.eliminate(
                    scrutinee_type,
                    value,
                    environment,
                    branches.len(),
                    |check, inside, _| check.infer(motive, inside),
                    |check, value| Ok(check.under(motive, environment, value)?),
                    |check, number, _| Ok(branch(check, number)?.0),
                    |check, number, inside, _, expected| {
                        let body = branch(check, number)?.1;
                        check.check(body, inside, expected)
                    },
                )
            }
        }
    }

    /// The type of a term that must be a type.
    pub(crate) fn infer_sort(&mut self, term: Term, environment: Environment) -> Rule<'s, (), R> {
        let type_ = self.infer(term, environment)?;
        self.is_sort(type_)
    }

    /// One binder of a function or of a function type of a finished term,
    /// in the environment of the binders before it: the type of its type,
    /// and its type. Its default has its type.
    fn binder(
        &mut self,
        binder: Binder,
        inside: Environment,
    ) -> Rule<'s, SortAndType<R::Unknown>, R> {
        let sort = self.infer(binder.type_, inside)?;
        let type_ = self.evaluate(binder.type_, inside)?;
        if let Default::Given(default) = binder.default {
            self.is_sort(sort)?;
            self.check(default, inside, type_)?;
        }
        Ok((sort, type_))
    }

    /// Refuses unless a term has a type, in an environment whose values
    /// are variables.
    ///
    /// # Errors
    ///
    /// What the rules refuse, and the unknown a rule waits on.
    pub fn check(
        &mut self,
        term: Term,
        environment: Environment,
        expected: Value<R::Unknown>,
    ) -> Rule<'s, (), R> {
        if let Form::Function {
            kind,
            binders,
            body,
        } = self.run.root().form(term)
        {
            let binders: Vec<Binder> = (0..binders.len()).map(|at| binders.get(at)).collect();
            return self.nested(|check| {
                check.function(
                    expected,
                    kind,
                    binders.len(),
                    environment,
                    |check, position, inside, _, _, _| {
                        let binder = binders[position];
                        let (sort, type_) = check.binder(binder, inside)?;
                        check.is_sort(sort)?;
                        Ok((binder.mark, type_))
                    },
                    |check, inside, result| check.check(body, inside, result),
                )
            });
        }
        let found = self.infer(term, environment)?;
        self.fits(found, expected)
    }

    /// The value of a term under one more value.
    fn under(
        &mut self,
        term: Term,
        environment: Environment,
        value: Value<R::Unknown>,
    ) -> Result<Value<R::Unknown>, Wrong> {
        let frame = self.state.region.frame(environment, 1);
        let start = self.state.region.frames[frame.0].start;
        self.state.region.give(start, value);
        self.evaluate(
            term,
            Environment {
                frame: Some(frame),
                visible: 1,
            },
        )
    }
}

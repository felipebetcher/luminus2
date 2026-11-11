//! Typing: the type of a term, and whether a term has a type.
//!
//! A telescope is the binders of a function type taken one at a time: the
//! type of the next binder, under the values given for those before it,
//! then the result. Every rule that meets a function type goes through it:
//! a call gives its arguments, a function and the branch of a `match` bind
//! variables. An elaborator takes the same steps as it reads the source,
//! since it needs the type of a binder before it has the argument.
//!
//! `infer` and `check` are the rules over a finished term. A function is
//! checked against a function type and never inferred, since the type of
//! its body is a value and no term: a function stands where a function
//! type is expected, which is where the language lets one be written.
//!
//! Time: one visit for each term and environment, through the memo of
//! types, a closed term counting once whatever its environment (Rocq keys
//! its typing cache the same way, `kernel/hConstr.ml`), plus the
//! conversions the rules ask. Space: one entry for each visit.

use luminus_terms::{Binder, Branch, Default, Form, Kind, Read, Term};

use crate::check::Check;
use crate::run::{Conversion, Refusal, Run, Wrong};
use crate::value::{Arguments, Closure, Environment, Frame, Global, RigidNode, Value};

/// The binders of a function type, some given.
#[derive(Clone, Copy, Debug)]
pub struct Telescope {
    closure: Closure,
    kind: Kind,
    frame: Frame,
    given: u32,
    count: u32,
}

impl Telescope {
    /// How many binders the function type has.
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
}

type Rule<'s, T, R> = Result<T, Refusal<<R as Run<'s>>::Unknown>>;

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
            Value::FunctionType(closure) => {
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
            other => Err(self.refuse(other, wrong)),
        }
    }

    fn next_binder(&self, telescope: &Telescope) -> Result<Binder, Wrong> {
        let node = self.state.region.closures[telescope.closure.0];
        self.state
            .binder(&self.run, node, telescope.given as usize)
            .map_err(|_| Wrong::ArgumentCount)
    }

    fn inside(telescope: &Telescope) -> Environment {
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

    /// The result type, once every binder has a value.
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
    pub(crate) fn fits(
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
            Form::Mention(target, site) => {
                let global = self.state.resolve(&self.run, root, target);
                Ok(self.state.declared_type(&self.run, global, root, site)?)
            }
            Form::Sort(..) => Ok(Value::Sort(None)),
            Form::Unknown(unknown) => Ok(self.run.type_of(unknown)),
            Form::Function { .. } => Err(Wrong::FunctionUnexpected.into()),
            Form::FunctionType {
                binders, result, ..
            } => {
                let binders: Vec<Binder> = (0..binders.len()).map(|at| binders.get(at)).collect();
                self.infer_function_type(&binders, result, environment)
            }
            Form::Application {
                function,
                arguments,
            } => {
                let arguments: Vec<Term> = arguments.iter().collect();
                self.infer_application(function, &arguments, environment)
            }
            Form::Match {
                scrutinee,
                motive,
                branches,
            } => {
                let branches: Vec<Option<Branch>> =
                    (0..branches.len()).map(|at| branches.get(at)).collect();
                self.infer_match(scrutinee, motive, &branches, environment)
            }
        }
    }

    /// Refuses unless a term is a type.
    pub(crate) fn infer_sort(&mut self, term: Term, environment: Environment) -> Rule<'s, (), R> {
        let type_ = self.infer(term, environment)?;
        match self.weak_head(type_)? {
            Value::Sort(_) => Ok(()),
            other => Err(self.refuse(other, Wrong::NotAType)),
        }
    }

    /// Checks one binder of a function or of a function type, in the
    /// environment of the binders before it, and gives its type.
    fn binder(&mut self, binder: Binder, inside: Environment) -> Rule<'s, Value<R::Unknown>, R> {
        self.infer_sort(binder.type_, inside)?;
        let type_ = self.evaluate(binder.type_, inside)?;
        if let Default::Given(default) = binder.default {
            self.check(default, inside, type_)?;
        }
        Ok(type_)
    }

    fn infer_function_type(
        &mut self,
        binders: &[Binder],
        result: Term,
        environment: Environment,
    ) -> Rule<'s, Value<R::Unknown>, R> {
        let frame = self.state.region.frame(environment, binders.len());
        let start = self.state.region.frames[frame.0].start;
        let inside = |visible: usize| Environment {
            frame: Some(frame),
            visible: visible as u32,
        };
        for (position, binder) in binders.iter().enumerate() {
            let type_ = self.binder(*binder, inside(position))?;
            let local = self.state.region.local(type_);
            self.state.region.give(start + position as u32, local);
        }
        self.infer_sort(result, inside(binders.len()))?;
        Ok(Value::Sort(None))
    }

    fn infer_application(
        &mut self,
        function: Term,
        arguments: &[Term],
        environment: Environment,
    ) -> Rule<'s, Value<R::Unknown>, R> {
        let function_type = self.infer(function, environment)?;
        let mut telescope = self.telescope(function_type)?;
        if telescope.count as usize != arguments.len() {
            return Err(Wrong::ArgumentCount.into());
        }
        let root = self.state.root;
        for &argument in arguments {
            let expected = self.parameter(&telescope)?;
            self.check(argument, environment, expected)?;
            let value = self
                .state
                .argument(&self.run, root, argument, environment)?;
            self.give(&mut telescope, value)?;
        }
        Ok(self.result(&telescope)?)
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
            return self
                .nested(|check| check.check_function(kind, &binders, body, environment, expected));
        }
        let found = self.infer(term, environment)?;
        self.fits(found, expected)
    }

    fn check_function(
        &mut self,
        kind: Kind,
        binders: &[Binder],
        body: Term,
        environment: Environment,
        expected: Value<R::Unknown>,
    ) -> Rule<'s, (), R> {
        let mut telescope = self.telescope_or(expected, Wrong::FunctionUnexpected)?;
        if telescope.kind != kind {
            return Err(Wrong::Kind.into());
        }
        if telescope.count as usize != binders.len() {
            return Err(Wrong::BinderCount.into());
        }
        let frame = self.state.region.frame(environment, binders.len());
        let start = self.state.region.frames[frame.0].start;
        let inside = |visible: usize| Environment {
            frame: Some(frame),
            visible: visible as u32,
        };
        for (position, binder) in binders.iter().enumerate() {
            if self.next_binder(&telescope)?.mark != binder.mark {
                return Err(Wrong::Mark.into());
            }
            let expected = self.parameter(&telescope)?;
            let found = self.binder(*binder, inside(position))?;
            self.fits(found, expected)?;
            let local = self.bind(&mut telescope)?;
            self.state.region.give(start + position as u32, local);
        }
        let result = self.result(&telescope)?;
        self.check(body, inside(binders.len()), result)
    }

    /// The value of a term under one more value.
    fn under(
        &mut self,
        term: Term,
        environment: Environment,
        value: Value<R::Unknown>,
    ) -> Result<(Environment, Value<R::Unknown>), Wrong> {
        let frame = self.state.region.frame(environment, 1);
        let start = self.state.region.frames[frame.0].start;
        self.state.region.give(start, value);
        let inside = Environment {
            frame: Some(frame),
            visible: 1,
        };
        Ok((inside, self.evaluate(term, inside)?))
    }

    fn infer_match(
        &mut self,
        scrutinee: Term,
        motive: Branch,
        branches: &[Option<Branch>],
        environment: Environment,
    ) -> Rule<'s, Value<R::Unknown>, R> {
        let scrutinee_type = self.infer(scrutinee, environment)?;
        let former = match self.weak_head(scrutinee_type)? {
            Value::Rigid(rigid) => self.state.region.rigids[rigid.0],
            other => return Err(self.refuse(other, Wrong::NotAnInductive)),
        };
        let Some(luminus_terms::Declaration::Former { .. }) =
            self.state.declaration(&self.run, former.global)
        else {
            return Err(Wrong::NotAnInductive.into());
        };
        let constructors = self.state.constructors(&self.run, former.global);
        if constructors.len() != branches.len() {
            return Err(Wrong::BranchCount.into());
        }

        let motive = self.run.root().branch_form(motive);
        if motive.names.len() != 1 {
            return Err(Wrong::BinderCount.into());
        }
        let motive = motive.body;
        let variable = self.state.region.local(scrutinee_type);
        let frame = self.state.region.frame(environment, 1);
        let start = self.state.region.frames[frame.0].start;
        self.state.region.give(start, variable);
        self.infer_sort(
            motive,
            Environment {
                frame: Some(frame),
                visible: 1,
            },
        )?;

        for (constructor, branch) in constructors.into_iter().zip(branches) {
            let branch = self
                .run
                .root()
                .branch_form(branch.ok_or(Wrong::MissingBranch)?);
            let (fields, body) = (branch.names.len(), branch.body);
            let global = Global {
                source: former.global.source,
                member: constructor,
            };
            let (constructed, inside) = self.constructed(former, global, fields, environment)?;
            let (_, expected) = self.under(motive, environment, constructed)?;
            self.check(body, inside, expected)?;
        }

        let root = self.state.root;
        let value = self
            .state
            .argument(&self.run, root, scrutinee, environment)?;
        Ok(self.under(motive, environment, value)?.1)
    }

    /// A constructor of the type of a scrutinee over new variables for its
    /// fields, and the environment of its branch: the variables, inside
    /// the environment of the `match`.
    fn constructed(
        &mut self,
        former: RigidNode,
        constructor: Global,
        fields: usize,
        environment: Environment,
    ) -> Rule<'s, (Value<R::Unknown>, Environment), R> {
        let parameters = former.arguments.unwrap_or(Arguments::NONE);
        let declared = self
            .state
            .declared_type(&self.run, constructor, former.at, former.site)?;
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
        let arguments = match self.weak_head(declared)? {
            Value::FunctionType(_) => {
                let mut telescope = self.telescope(declared)?;
                if telescope.count as usize != count {
                    return Err(Wrong::FieldCount.into());
                }
                for position in 0..given.count {
                    let value = if position < parameters.count {
                        let value = self.state.region.value(parameters.start + position);
                        let value = value.ok_or(Wrong::Malformed)?;
                        self.give(&mut telescope, value)?;
                        value
                    } else {
                        self.bind(&mut telescope)?
                    };
                    self.state.region.give(given.start + position, value);
                }
                Some(given)
            }
            _ if count == 0 => None,
            _ => return Err(Wrong::FieldCount.into()),
        };
        let constructed = self.state.region.rigid(RigidNode {
            global: constructor,
            arguments,
            ..former
        });
        Ok((constructed, inside))
    }
}

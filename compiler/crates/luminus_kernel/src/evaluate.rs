//! Evaluation: from a term and an environment to a value.
//!
//! Normalization by evaluation with no substitution, glued (Kovács,
//! smalltt, `README.md` and `src/Evaluation.hs`): a mention of a definition
//! is not opened. It is a neutral value whose head is the definition, small
//! and the same wherever it is mentioned, and the value with the head
//! opened is computed when first asked and kept in the neutral's cell. An
//! elimination of such a neutral is a neutral again, so a comparison can
//! try the two as written before it opens either.
//!
//! An argument that is a call or a `match` is suspended and computed at
//! most once; a proof handed to a function that never looks at it is never
//! run. Any other argument is cheap and evaluated at once.
//!
//! One evaluator reads the terms of the block in work, a builder or a
//! frozen block, and those of every block it reaches: a closure names its
//! instance, and the instance its block.
//!
//! Time: O(1) for each step, and for a variable one step for each frame
//! between it and its binder. Space: O(1) for each step, in the region. A
//! call, a branch taken and a definition opened go on in a loop, so the
//! nesting of evaluation is that of the terms, not the length of the
//! computation.

use std::fmt::Debug;
use std::hash::Hash;

use luminus_terms::{Binder, Block, BranchForm, Declaration, Form, Kind, Read, Site, Target, Term};

use crate::run::{Limits, Run, Wrong};
use crate::value::{
    Arguments, Closure, ClosureNode, Elimination, Environment, Global, Head, Instance,
    InstanceNode, Neutral, Region, RigidNode, Source, Suspended, SuspensionNode, Value,
};

struct SourceNode<'s> {
    /// None for the block in work.
    block: Option<&'s Block>,
    /// For each slot of the block's imports read so far, what it names.
    resolved: Vec<Option<Global>>,
}

/// The state of one check, apart from who runs it.
pub(crate) struct State<'s, U> {
    pub(crate) region: Region<U>,
    sources: Vec<SourceNode<'s>>,
    /// The reading of the block in work.
    pub(crate) root: Instance,
    steps: u64,
    depth: u32,
}

/// What an elimination comes to: a value, or a term to go on with.
enum Step<U> {
    Done(Value<U>),
    Enter(ClosureNode),
}

impl<'s, U: Copy + Eq + Ord + Hash + Debug> State<'s, U> {
    pub(crate) fn new(mut region: Region<U>, limits: Limits) -> Self {
        region.clear();
        let root = Instance(region.instances.push(InstanceNode {
            source: Source(0),
            under: None,
        }));
        Self {
            region,
            sources: vec![SourceNode {
                block: None,
                resolved: Vec::new(),
            }],
            root,
            steps: limits.steps,
            depth: limits.depth,
        }
    }

    pub(crate) fn step(&mut self) -> Result<(), Wrong> {
        self.steps = self.steps.checked_sub(1).ok_or(Wrong::Bound)?;
        Ok(())
    }

    /// One level of nesting, refused at the bound.
    pub(crate) fn enter(&mut self) -> Result<(), Wrong> {
        self.depth = self.depth.checked_sub(1).ok_or(Wrong::Bound)?;
        Ok(())
    }

    pub(crate) fn leave(&mut self) {
        self.depth += 1;
    }

    fn nested<T>(
        &mut self,
        inside: impl FnOnce(&mut Self) -> Result<T, Wrong>,
    ) -> Result<T, Wrong> {
        self.enter()?;
        let result = inside(self);
        self.leave();
        result
    }

    fn block(&self, instance: Instance) -> Option<&'s Block> {
        self.sources[self.region.instances[instance.0].source.0 as usize].block
    }

    pub(crate) fn form<'a, R: Run<'s, Unknown = U>>(
        &self,
        run: &'a R,
        instance: Instance,
        term: Term,
    ) -> Form<'a, U>
    where
        's: 'a,
    {
        match self.block(instance) {
            None => run.root().form(term),
            Some(block) => block.form(term).with_unknown(|never| match never {}),
        }
    }

    fn branch<'a, R: Run<'s, Unknown = U>>(
        &self,
        run: &'a R,
        closure: ClosureNode,
        number: usize,
    ) -> Result<BranchForm<'a>, Wrong>
    where
        's: 'a,
    {
        let Form::Match { branches, .. } = self.form(run, closure.instance, closure.term) else {
            return Err(Wrong::Malformed);
        };
        let branch = branches.get(number).ok_or(Wrong::Malformed)?;
        Ok(match self.block(closure.instance) {
            None => run.root().branch_form(branch),
            Some(block) => block.branch_form(branch),
        })
    }

    /// The kind of a function or of a function type, how many binders it
    /// has, and its body or its result.
    pub(crate) fn shape<R: Run<'s, Unknown = U>>(
        &self,
        run: &R,
        closure: ClosureNode,
    ) -> Result<(Kind, usize, Term), Wrong> {
        match self.form(run, closure.instance, closure.term) {
            Form::FunctionType {
                kind,
                binders,
                result: inside,
            }
            | Form::Function {
                kind,
                binders,
                body: inside,
            } => Ok((kind, binders.len(), inside)),
            _ => Err(Wrong::Malformed),
        }
    }

    pub(crate) fn binder<R: Run<'s, Unknown = U>>(
        &self,
        run: &R,
        closure: ClosureNode,
        position: usize,
    ) -> Result<Binder, Wrong> {
        match self.form(run, closure.instance, closure.term) {
            Form::FunctionType { binders, .. } | Form::Function { binders, .. }
                if position < binders.len() =>
            {
                Ok(binders.get(position))
            }
            _ => Err(Wrong::Malformed),
        }
    }

    /// The free range of the term of a closure.
    pub(crate) fn free_range<R: Run<'s, Unknown = U>>(&self, run: &R, closure: ClosureNode) -> u32 {
        match self.block(closure.instance) {
            None => run.root().free_range(closure.term),
            Some(block) => block.free_range(closure.term),
        }
    }

    /// Whether two closures read one term of one block.
    pub(crate) fn same_term(&self, left: ClosureNode, right: ClosureNode) -> bool {
        let source = |closure: ClosureNode| self.region.instances[closure.instance.0].source;
        left.term == right.term && self.same_block(source(left), source(right))
    }

    fn same_block(&self, left: Source, right: Source) -> bool {
        match (
            self.sources[left.0 as usize].block,
            self.sources[right.0 as usize].block,
        ) {
            (None, None) => true,
            (Some(left), Some(right)) => std::ptr::eq(left, right),
            _ => false,
        }
    }

    pub(crate) fn same_global(&self, left: Global, right: Global) -> bool {
        left.member == right.member && self.same_block(left.source, right.source)
    }

    /// The member a mention names. O(1); the first reading of a slot of a
    /// block's imports adds the block it names to those of the check.
    pub(crate) fn resolve<R: Run<'s, Unknown = U>>(
        &mut self,
        run: &R,
        instance: Instance,
        target: Target,
    ) -> Global {
        let source = self.region.instances[instance.0].source;
        let import = match target {
            Target::Own(member) => return Global { source, member },
            Target::Imported(import) => import,
        };
        let node = &self.sources[source.0 as usize];
        if let Some(Some(global)) = node.resolved.get(import.index()) {
            return *global;
        }
        let (block, member) = match node.block {
            None => run.imported(import),
            Some(block) => block.imported(import),
        };
        let global = Global {
            source: Source(self.sources.len() as u32),
            member,
        };
        self.sources.push(SourceNode {
            block: Some(block),
            resolved: Vec::new(),
        });
        let resolved = &mut self.sources[source.0 as usize].resolved;
        if resolved.len() <= import.index() {
            resolved.resize(import.index() + 1, None);
        }
        resolved[import.index()] = Some(global);
        global
    }

    pub(crate) fn declaration<R: Run<'s, Unknown = U>>(
        &self,
        run: &R,
        global: Global,
    ) -> Option<Declaration> {
        match self.sources[global.source.0 as usize].block {
            None => run.declared(global.member),
            Some(block) => block.declaration(global.member),
        }
    }

    pub(crate) fn constructors<R: Run<'s, Unknown = U>>(
        &self,
        run: &R,
        former: Global,
    ) -> Vec<luminus_terms::Member> {
        match self.sources[former.source.0 as usize].block {
            None => run.root().constructors(former.member).to_vec(),
            Some(block) => block.constructors(former.member).to_vec(),
        }
    }

    pub(crate) fn height<R: Run<'s, Unknown = U>>(&self, run: &R, global: Global) -> u32 {
        match self.sources[global.source.0 as usize].block {
            None => run.root().height(global.member),
            Some(block) => block.height(global.member),
        }
    }

    /// The reading of the block of a member mentioned at a site of an
    /// instance: the instance itself for a member of its own block, which
    /// stands at the block's levels, and a new reading under the mention
    /// otherwise.
    fn instance_of(&mut self, global: Global, at: Instance, site: Option<Site>) -> Instance {
        if self.same_block(global.source, self.region.instances[at.0].source) {
            return at;
        }
        Instance(self.region.instances.push(InstanceNode {
            source: global.source,
            under: Some((at, site)),
        }))
    }

    /// The declared type of a member mentioned at a site of an instance.
    pub(crate) fn declared_type<R: Run<'s, Unknown = U>>(
        &mut self,
        run: &R,
        global: Global,
        at: Instance,
        site: Option<Site>,
    ) -> Result<Value<U>, Wrong> {
        let declaration = self.declaration(run, global).ok_or(Wrong::Undeclared)?;
        let instance = self.instance_of(global, at, site);
        self.evaluate(run, instance, declaration.type_(), Environment::EMPTY)
    }

    pub(crate) fn lookup(
        &self,
        mut environment: Environment,
        mut index: u32,
    ) -> Result<Value<U>, Wrong> {
        loop {
            let frame = self.region.frames[environment.frame.ok_or(Wrong::Malformed)?.0];
            if index < environment.visible {
                let position = frame.start + environment.visible - 1 - index;
                return self.region.value(position).ok_or(Wrong::Malformed);
            }
            index -= environment.visible;
            environment = frame.parent;
        }
    }

    pub(crate) fn evaluate<R: Run<'s, Unknown = U>>(
        &mut self,
        run: &R,
        instance: Instance,
        term: Term,
        environment: Environment,
    ) -> Result<Value<U>, Wrong> {
        let mut closure = ClosureNode {
            instance,
            term,
            environment,
        };
        loop {
            self.step()?;
            let ClosureNode {
                instance,
                term,
                environment,
            } = closure;
            let step = match self.form(run, instance, term) {
                Form::Variable(index) => return self.lookup(environment, index),
                Form::Mention(target, site) => return self.mention(run, instance, target, site),
                Form::Sort(class, _) => return Ok(Value::Sort(class)),
                Form::FunctionType { .. } => {
                    return Ok(Value::FunctionType(self.region.closure(closure)));
                }
                Form::Function { .. } => return Ok(Value::Function(self.region.closure(closure))),
                Form::Unknown(unknown) => return Ok(Value::Unknown(unknown)),
                Form::Application {
                    function,
                    arguments,
                } => {
                    let function =
                        self.nested(|state| state.evaluate(run, instance, function, environment))?;
                    let given = self.region.reserve(arguments.len());
                    for (position, argument) in arguments.iter().enumerate() {
                        let value = self.argument(run, instance, argument, environment)?;
                        self.region.give(given.start + position as u32, value);
                    }
                    self.apply(run, function, given)?
                }
                Form::Match { scrutinee, .. } => {
                    let scrutinee =
                        self.nested(|state| state.evaluate(run, instance, scrutinee, environment))?;
                    self.scrutinize(run, scrutinee, closure, None)?
                }
            };
            match step {
                Step::Done(value) => return Ok(value),
                Step::Enter(next) => closure = next,
            }
        }
    }

    /// The value of a term that stands as an argument.
    pub(crate) fn argument<R: Run<'s, Unknown = U>>(
        &mut self,
        run: &R,
        instance: Instance,
        term: Term,
        environment: Environment,
    ) -> Result<Value<U>, Wrong> {
        match self.form(run, instance, term) {
            Form::Application { .. } | Form::Match { .. } => {
                let suspension = self.region.suspensions.push(SuspensionNode {
                    closure: ClosureNode {
                        instance,
                        term,
                        environment,
                    },
                    forced: None,
                });
                Ok(Value::Suspended(Suspended(suspension)))
            }
            _ => self.evaluate(run, instance, term, environment),
        }
    }

    fn mention<R: Run<'s, Unknown = U>>(
        &mut self,
        run: &R,
        at: Instance,
        target: Target,
        site: Option<Site>,
    ) -> Result<Value<U>, Wrong> {
        let global = self.resolve(run, at, target);
        match self.declaration(run, global).ok_or(Wrong::Undeclared)? {
            Declaration::Definition { .. } => {
                let head = Head::Definition { global, at, site };
                Ok(self.region.neutral(head, None, None))
            }
            _ => Ok(self.region.rigid(RigidNode {
                global,
                at,
                site,
                arguments: None,
            })),
        }
    }

    /// The neutral that eliminates a value whose head does not reduce.
    fn eliminated(&mut self, value: Value<U>, elimination: Elimination) -> Result<Step<U>, Wrong> {
        let (head, of) = match value {
            Value::Local(local) => (Head::Local(local), None),
            Value::Unknown(unknown) => (Head::Unknown(unknown), None),
            Value::Neutral(neutral) => (self.region.neutrals[neutral.0].head, Some(neutral)),
            _ => return Err(Wrong::Malformed),
        };
        Ok(Step::Done(self.region.neutral(head, of, Some(elimination))))
    }

    fn apply<R: Run<'s, Unknown = U>>(
        &mut self,
        run: &R,
        function: Value<U>,
        arguments: Arguments,
    ) -> Result<Step<U>, Wrong> {
        match self.force(run, function)? {
            Value::Function(closure) => {
                let closure = self.region.closures[closure.0];
                let (_, count, body) = self.shape(run, closure)?;
                if count != arguments.count as usize {
                    return Err(Wrong::Malformed);
                }
                let frame = self.region.frame_over(closure.environment, arguments.start);
                Ok(Step::Enter(ClosureNode {
                    instance: closure.instance,
                    term: body,
                    environment: Environment {
                        frame: Some(frame),
                        visible: arguments.count,
                    },
                }))
            }
            Value::Rigid(rigid) => {
                let rigid = self.region.rigids[rigid.0];
                if rigid.arguments.is_some() {
                    return Err(Wrong::Malformed);
                }
                Ok(Step::Done(self.region.rigid(RigidNode {
                    arguments: Some(arguments),
                    ..rigid
                })))
            }
            stuck => self.eliminated(stuck, Elimination::Apply(arguments)),
        }
    }

    /// The `match` of a closure on the value of its scrutinee. `made` is
    /// the closure in the region, where it is there already.
    fn scrutinize<R: Run<'s, Unknown = U>>(
        &mut self,
        run: &R,
        scrutinee: Value<U>,
        closure: ClosureNode,
        made: Option<Closure>,
    ) -> Result<Step<U>, Wrong> {
        match self.force(run, scrutinee)? {
            Value::Rigid(rigid) => {
                let rigid = self.region.rigids[rigid.0];
                let Some(Declaration::Constructor { number, .. }) =
                    self.declaration(run, rigid.global)
                else {
                    return Err(Wrong::Malformed);
                };
                let branch = self.branch(run, closure, number as usize)?;
                let fields = branch.names.len() as u32;
                let given = rigid.arguments.unwrap_or(Arguments::NONE);
                // The fields are the last arguments: the parameters of the
                // type come before them.
                let parameters = given.count.checked_sub(fields).ok_or(Wrong::Malformed)?;
                let frame = self
                    .region
                    .frame_over(closure.environment, given.start + parameters);
                Ok(Step::Enter(ClosureNode {
                    instance: closure.instance,
                    term: branch.body,
                    environment: Environment {
                        frame: Some(frame),
                        visible: fields,
                    },
                }))
            }
            stuck => {
                let made = made.unwrap_or_else(|| self.region.closure(closure));
                self.eliminated(stuck, Elimination::Match(made))
            }
        }
    }

    fn finish<R: Run<'s, Unknown = U>>(
        &mut self,
        run: &R,
        step: Step<U>,
    ) -> Result<Value<U>, Wrong> {
        match step {
            Step::Done(value) => Ok(value),
            Step::Enter(closure) => self.nested(|state| {
                state.evaluate(run, closure.instance, closure.term, closure.environment)
            }),
        }
    }

    /// The value with what is suspended computed and a solved unknown at
    /// its head replaced. No definition is opened.
    pub(crate) fn force<R: Run<'s, Unknown = U>>(
        &mut self,
        run: &R,
        mut value: Value<U>,
    ) -> Result<Value<U>, Wrong> {
        loop {
            value = match value {
                Value::Suspended(suspended) => {
                    let node = self.region.suspensions[suspended.0];
                    match node.forced {
                        Some(forced) => forced,
                        None => {
                            let closure = node.closure;
                            let forced = self.nested(|state| {
                                state.evaluate(
                                    run,
                                    closure.instance,
                                    closure.term,
                                    closure.environment,
                                )
                            })?;
                            self.region.force(suspended, forced);
                            forced
                        }
                    }
                }
                Value::Unknown(unknown) => match run.solution(unknown) {
                    Some(solution) => solution,
                    None => return Ok(value),
                },
                Value::Neutral(neutral)
                    if matches!(self.region.neutrals[neutral.0].head, Head::Unknown(_)) =>
                {
                    match self.unfolded(run, neutral)? {
                        Some(solved) => solved,
                        None => return Ok(value),
                    }
                }
                _ => return Ok(value),
            };
        }
    }

    /// A neutral with its head opened one step: the body of the definition
    /// or the solution of the unknown, under the neutral's eliminations.
    /// None where the head is a local or an unsolved unknown. Computed once
    /// for each neutral.
    pub(crate) fn unfolded<R: Run<'s, Unknown = U>>(
        &mut self,
        run: &R,
        neutral: Neutral<U>,
    ) -> Result<Option<Value<U>>, Wrong> {
        let node = self.region.neutrals[neutral.0];
        if node.unfolded.is_some() {
            return Ok(node.unfolded);
        }
        let opened = match (node.of, node.head) {
            (Some(of), _) => self.nested(|state| state.unfolded(run, of))?,
            (None, Head::Local(_)) => None,
            (None, Head::Unknown(unknown)) => run.solution(unknown),
            (None, Head::Definition { global, at, site }) => {
                let Some(Declaration::Definition { body, .. }) = self.declaration(run, global)
                else {
                    return Err(Wrong::Malformed);
                };
                let instance = self.instance_of(global, at, site);
                Some(self.nested(|state| state.evaluate(run, instance, body, Environment::EMPTY))?)
            }
        };
        let Some(opened) = opened else {
            return Ok(None);
        };
        let step = match node.elimination {
            None => Step::Done(opened),
            Some(Elimination::Apply(arguments)) => self.apply(run, opened, arguments)?,
            Some(Elimination::Match(made)) => {
                let closure = self.region.closures[made.0];
                self.scrutinize(run, opened, closure, Some(made))?
            }
        };
        let value = self.finish(run, step)?;
        self.region.unfold(neutral, value);
        Ok(Some(value))
    }

    /// The value with definitions opened until its head is none.
    pub(crate) fn weak_head<R: Run<'s, Unknown = U>>(
        &mut self,
        run: &R,
        mut value: Value<U>,
    ) -> Result<Value<U>, Wrong> {
        loop {
            value = self.force(run, value)?;
            let Value::Neutral(neutral) = value else {
                return Ok(value);
            };
            match self.unfolded(run, neutral)? {
                Some(opened) => value = opened,
                None => return Ok(value),
            }
            self.step()?;
        }
    }

    /// The unknown at the head of a forced value, if one is.
    pub(crate) fn flexible(&self, value: Value<U>) -> Option<U> {
        match value {
            Value::Unknown(unknown) => Some(unknown),
            Value::Neutral(neutral) => match self.region.neutrals[neutral.0].head {
                Head::Unknown(unknown) => Some(unknown),
                _ => None,
            },
            _ => None,
        }
    }
}

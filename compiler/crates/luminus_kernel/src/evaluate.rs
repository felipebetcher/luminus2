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
//! A sequence is evaluated in a loop: one frame holds the names of all its
//! statements, each statement is evaluated in order into its slots, with
//! the names before it visible, and the result goes on in the same loop.
//! The environment of the statement after `i` names is that frame with `i`
//! of its values visible, so no environment is copied and a name of the
//! sequence is found in one step. O(the statements) in time and in space,
//! and no nesting for their number. The value of a statement is computed
//! when the statement is reached, with no definition opened, so reading a
//! name later never computes through the names before it. The same layout
//! serves the rule of a sequence (`typing.rs`), which gives each slot a
//! binding: a local that has the value.
//!
//! Time: O(1) for each step, and for a variable one step for each frame
//! between it and its binder. Space: O(1) for each step, in the region. A
//! call, a branch taken, a sequence and a definition opened go on in a
//! loop, so the nesting of evaluation is that of the terms, not the length
//! of the computation. What still nests is opening: a comparison that has
//! to compute a value through a chain of definitions or of bindings, each
//! waiting on the one before, nests one level for each link, within the
//! bound of depth.

use std::fmt::Debug;
use std::hash::Hash;

use luminus_terms::{
    Binder, Block, BranchForm, Declaration, Form, Kind, Read, SequenceStatement, Site,
    StatementCursor, Target, Term,
};

use std::sync::Arc;

use luminus_structures::{GrowingStack, deeper};

use crate::run::{Limits, Part, Run, Wrong};
use crate::value::{
    Arguments, Closure, ClosureNode, Elimination, Environment, Flexible, FlexibleNode, Frame,
    Global, Head, Instance, InstanceNode, Neutral, Region, RigidNode, Source, Suspended,
    SuspensionNode, Value,
};

struct SourceNode<'s> {
    /// None for the block in work.
    block: Option<&'s Arc<Block>>,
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
    /// The stack the walks of the check nest on (`nested`).
    pub(crate) stack: GrowingStack,
    /// Whether two calls of one definition that wait are compared by their
    /// arguments (`Check::convert_at_last`).
    pub(crate) at_last: bool,
    /// Whether a comparison that meets an unknown asks whoever runs the
    /// rules to solve it. The unification of indices solves none
    /// (`unify.rs`).
    pub(crate) solving: bool,
    /// The source of each block of types the rules write themselves, once
    /// it is read, by the address of the block.
    own_blocks: Vec<(*const Block, Source)>,
    /// How many comparisons that set levels aside are in work
    /// (`Check::levels_aside`).
    pub(crate) levels_aside: u32,
    /// The pairs of equalities whose rows a comparison is inside of, the
    /// outermost first (`convert.rs`, `compare_equalities`).
    pub(crate) rows_in_work: Vec<[Value<U>; 2]>,
}

/// An arm of a `match`: its motive, the branch a constructor takes, the
/// default branch, or the proof a `match` on a quotient holds that its
/// branch gives one value for related values.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Arm {
    Motive,
    Constructor(u32),
    Default,
    Respects,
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
            stack: GrowingStack::new(limits.stack),
            at_last: false,
            solving: true,
            own_blocks: Vec::new(),
            rows_in_work: Vec::new(),
            levels_aside: 0,
        }
    }

    pub(crate) fn step(&mut self) -> Result<(), Wrong> {
        self.steps = self.steps.checked_sub(1).ok_or(Wrong::Bound)?;
        Ok(())
    }

    /// One level of a walk that nests, on a stack that grows: refused
    /// where the stack may grow no more.
    pub(crate) fn nested<T, E: From<Wrong>>(
        &mut self,
        inside: impl FnOnce(&mut Self) -> Result<T, E>,
    ) -> Result<T, E> {
        deeper(self, |state| &mut state.stack, inside).unwrap_or_else(|| Err(Wrong::Bound.into()))
    }

    pub(crate) fn block(&self, instance: Instance) -> Option<&'s Block> {
        self.sources[self.region.instances[instance.0].source.0 as usize]
            .block
            .map(|block| &**block)
    }

    /// The value of a binding, for a rule that reads it: where the
    /// binding is provisional, what is typed leans on it from here on.
    /// None for a variable.
    pub(crate) fn opened_local(&mut self, local: crate::value::Local<U>) -> Option<Value<U>> {
        let node = &mut self.region.locals[local.0];
        if node.provisional.is_some() {
            node.relied = true;
        }
        node.value
    }

    /// Whether a definition is stated or known to be an action: one that
    /// is not decided yet is read as none.
    pub(crate) fn is_action<R: Run<'s, Unknown = U>>(&self, run: &R, global: Global) -> bool {
        match self.sources[global.source.0 as usize].block {
            None => run.acts(global.member) == Some(true),
            Some(block) => {
                run.read(block, global.member, Part::Acts);
                block.acts(global.member).is_action()
            }
        }
    }

    /// Whether a member is stated to give a proof at any arguments. O(1).
    pub(crate) fn gives_proof<R: Run<'s, Unknown = U>>(&self, run: &R, global: Global) -> bool {
        match self.sources[global.source.0 as usize].block {
            None => run.root().gives_proof(global.member),
            Some(block) => block.gives_proof(global.member),
        }
    }

    /// A reading of a block that no block of the program imports: the
    /// types the rules write themselves (`equality.rs`). The block is one
    /// source of the check, however often it is asked. O(those blocks),
    /// which are a handful.
    pub(crate) fn reading_of(&mut self, block: &'s Arc<Block>) -> Result<Instance, Wrong> {
        let address = Arc::as_ptr(block);
        let known = self.own_blocks.iter().find(|own| own.0 == address);
        let source = match known {
            Some(&(_, source)) => source,
            None => {
                let source = Source(self.sources.len() as u32);
                self.sources.push(SourceNode {
                    block: Some(block),
                    resolved: Vec::new(),
                });
                self.own_blocks.push((address, source));
                source
            }
        };
        let root = self.root;
        self.instance_under(root, None, source)
    }

    /// The block of a source; none for the block in work.
    pub(crate) fn block_at(&self, source: Source) -> Option<&'s Arc<Block>> {
        self.sources[source.0 as usize].block
    }

    /// The block of a member; none for the block in work.
    pub(crate) fn block_of(&self, global: Global) -> Option<&'s Arc<Block>> {
        self.sources[global.source.0 as usize].block
    }

    /// The mention an instance is read under; none for the block in work.
    pub(crate) fn under(&self, instance: Instance) -> Option<(Instance, Option<Site>)> {
        self.region.instances[instance.0].under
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

    /// The branch a `match` takes for the constructor of a number: its
    /// own, or the default one.
    fn branch<'a, R: Run<'s, Unknown = U>>(
        &self,
        run: &'a R,
        closure: ClosureNode,
        arm: Arm,
    ) -> Result<BranchForm<'a>, Wrong>
    where
        's: 'a,
    {
        let Form::Match {
            motive,
            branches,
            default,
            respects,
            ..
        } = self.form(run, closure.instance, closure.term)
        else {
            return Err(Wrong::Malformed);
        };
        let branch = match arm {
            Arm::Motive => Some(motive),
            Arm::Constructor(number) => branches.get(number).or(default),
            Arm::Default => default,
            Arm::Respects => respects,
        };
        Ok(self.branch_form(run, closure.instance, branch.ok_or(Wrong::Malformed)?))
    }

    /// The kind of a function or of a function type, how many binders it
    /// has, and its body or its result. A tuple type has its fields for
    /// binders and nothing under them.
    pub(crate) fn shape<R: Run<'s, Unknown = U>>(
        &self,
        run: &R,
        closure: ClosureNode,
    ) -> Result<(Kind, usize, Option<Term>), Wrong> {
        match self.form(run, closure.instance, closure.term) {
            Form::TupleType { binders } => Ok((Kind::Runs, binders.len(), None)),
            Form::FunctionType {
                kind,
                binders,
                result: inside,
            }
            | Form::Function {
                kind,
                binders,
                body: inside,
            } => Ok((kind, binders.len(), Some(inside))),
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
            Form::FunctionType { binders, .. }
            | Form::Function { binders, .. }
            | Form::TupleType { binders }
                if position < binders.len() =>
            {
                Ok(binders.get(position))
            }
            _ => Err(Wrong::Malformed),
        }
    }

    /// The text of a name of the block a closure reads.
    pub(crate) fn text<'a, R: Run<'s, Unknown = U>>(
        &self,
        run: &'a R,
        closure: ClosureNode,
        name: luminus_terms::Name,
    ) -> &'a str
    where
        's: 'a,
    {
        match self.block(closure.instance) {
            None => run.root().text(name),
            Some(block) => block.text(name),
        }
    }

    /// The branches of the `match` of a closure: the number of the
    /// constructor of each and how many fields it binds, its hypotheses
    /// aside, in the order of the numbers, and whether there is a default
    /// one. The proof a `match` on a quotient holds is no branch of
    /// these: no value reads it.
    pub(crate) fn match_branches<R: Run<'s, Unknown = U>>(
        &self,
        run: &R,
        closure: ClosureNode,
    ) -> Result<(Vec<(u32, usize)>, bool), Wrong> {
        let Form::Match {
            branches, default, ..
        } = self.form(run, closure.instance, closure.term)
        else {
            return Err(Wrong::Malformed);
        };
        let written = branches
            .iter()
            .map(|(number, branch)| {
                let form = self.branch_form(run, closure.instance, branch);
                (number, form.names.len() - form.hypotheses.len())
            })
            .collect();
        Ok((written, default.is_some()))
    }

    /// The body of an arm of the `match` of a closure at values for the
    /// names it binds.
    pub(crate) fn enter_branch<R: Run<'s, Unknown = U>>(
        &mut self,
        run: &R,
        closure: ClosureNode,
        arm: Arm,
        values: &[Value<U>],
    ) -> Result<Value<U>, Wrong> {
        let body = self.branch_body(run, closure, arm, values)?;
        self.evaluate(run, body.instance, body.term, body.environment)
    }

    /// The body of an arm of the `match` of a closure, with the
    /// environment of values for the fields it binds and of new
    /// variables for its hypotheses, not evaluated.
    pub(crate) fn branch_body<R: Run<'s, Unknown = U>>(
        &mut self,
        run: &R,
        closure: ClosureNode,
        arm: Arm,
        values: &[Value<U>],
    ) -> Result<ClosureNode, Wrong> {
        let form = self.branch(run, closure, arm)?;
        if form.names.len() - form.hypotheses.len() != values.len() {
            return Err(Wrong::Malformed);
        }
        let given = self.region.reserve(values.len());
        for (position, value) in values.iter().enumerate() {
            self.region.give(given.start + position as u32, *value);
        }
        let environment = self.under_names(
            run,
            closure.instance,
            closure.environment,
            given.start,
            form,
        )?;
        Ok(ClosureNode {
            instance: closure.instance,
            term: form.body,
            environment,
        })
    }

    /// The environment of the body of a branch: its fields, which are in
    /// the region from `fields` on, then its hypotheses. A branch with no
    /// hypothesis has its frame over the fields where they are. One with
    /// some has a frame of its own: the fields copied, then for each
    /// hypothesis a new variable of the type the branch states, which is
    /// evaluated only where a rule asks it. A hypothesis is a proof, so
    /// which variable stands for it changes no comparison.
    ///
    /// Time and space: O(1) with no hypothesis, else O(the names).
    pub(crate) fn under_names<R: Run<'s, Unknown = U>>(
        &mut self,
        run: &R,
        instance: Instance,
        outside: Environment,
        fields: u32,
        form: luminus_terms::BranchForm<'_>,
    ) -> Result<Environment, Wrong> {
        let names = form.names.len() as u32;
        let count = names - form.hypotheses.len() as u32;
        if form.hypotheses.is_empty() {
            let frame = self.region.frame_over(outside, fields);
            return Ok(Environment::of(outside, frame, count));
        }
        let frame = self.region.frame(outside, names as usize);
        let start = self.region.frames[frame.0].start;
        for field in 0..count {
            let value = self.region.value(fields + field).ok_or(Wrong::Malformed)?;
            self.region.give(start + field, value);
        }
        self.hypotheses(run, instance, outside, frame, count, form.hypotheses)?;
        Ok(Environment::of(outside, frame, names))
    }

    /// Gives the values of a frame after its first `before` a new
    /// variable for each hypothesis, of the type stated for it under the
    /// values before it.
    pub(crate) fn hypotheses<R: Run<'s, Unknown = U>>(
        &mut self,
        run: &R,
        instance: Instance,
        outside: Environment,
        frame: crate::value::Frame,
        before: u32,
        types: luminus_terms::Terms<'_>,
    ) -> Result<(), Wrong> {
        let start = self.region.frames[frame.0].start;
        for (position, type_) in types.iter().enumerate() {
            let at = before + position as u32;
            let inside = Environment::of(outside, frame, at);
            let type_ = self.argument(run, instance, type_, inside)?;
            let variable = self.region.local(type_);
            self.region.give(start + at, variable);
        }
        Ok(())
    }

    /// The value of a branch of the block in work at values for its
    /// fields, with new variables for its hypotheses.
    pub(crate) fn branch_at<R: Run<'s, Unknown = U>>(
        &mut self,
        run: &R,
        branch: luminus_terms::Branch,
        environment: Environment,
        fields: &[Value<U>],
    ) -> Result<Value<U>, Wrong> {
        let instance = self.root;
        let form = self.branch_form(run, instance, branch);
        if form.fields() != fields.len() {
            return Err(Wrong::Malformed);
        }
        let given = self.region.reserve(fields.len());
        for (position, value) in fields.iter().enumerate() {
            self.region.give(given.start + position as u32, *value);
        }
        let inside = self.under_names(run, instance, environment, given.start, form)?;
        self.evaluate(run, instance, form.body, inside)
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

    pub(crate) fn same_block(&self, left: Source, right: Source) -> bool {
        match (
            self.sources[left.0 as usize].block,
            self.sources[right.0 as usize].block,
        ) {
            (None, None) => true,
            (Some(left), Some(right)) => Arc::ptr_eq(left, right),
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
            Some(block) => {
                let block: &'s Block = block;
                block.imported(import)
            }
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

    /// What a member is, read for one part of it. Every read of a member
    /// of another block goes through here and `constructors`, and is told
    /// to whoever runs the rules.
    pub(crate) fn declaration<R: Run<'s, Unknown = U>>(
        &self,
        run: &R,
        global: Global,
        part: Part,
    ) -> Option<Declaration> {
        match self.sources[global.source.0 as usize].block {
            None => run.declared(global.member),
            Some(block) => {
                run.read(block, global.member, part);
                block.declaration(global.member)
            }
        }
    }

    pub(crate) fn constructors<R: Run<'s, Unknown = U>>(
        &self,
        run: &R,
        former: Global,
    ) -> Vec<luminus_terms::Member> {
        match self.sources[former.source.0 as usize].block {
            None => run.root().constructors(former.member).to_vec(),
            Some(block) => {
                run.read(block, former.member, Part::Constructors);
                block.constructors(former.member).to_vec()
            }
        }
    }

    pub(crate) fn height<R: Run<'s, Unknown = U>>(&self, run: &R, global: Global) -> u32 {
        match self.sources[global.source.0 as usize].block {
            None => run.root().height(global.member),
            Some(block) => block.height(global.member),
        }
    }

    /// The declared type of a member mentioned at a site of an instance.
    pub(crate) fn declared_type<R: Run<'s, Unknown = U>>(
        &mut self,
        run: &R,
        global: Global,
        at: Instance,
        site: Option<Site>,
    ) -> Result<Value<U>, Wrong> {
        let declaration = self
            .declaration(run, global, Part::Type)
            .ok_or(Wrong::Undeclared)?;
        let instance = self.instance_of(run, global, at, site)?;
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

    /// An environment without its `under` innermost values. O(1) for each
    /// frame it leaves. Where it takes every visible value of a frame the
    /// answer is the environment outside that frame, which is the same
    /// scope (`Environment::of`).
    pub(crate) fn outside(
        &self,
        mut environment: Environment,
        mut under: u32,
    ) -> Result<Environment, Wrong> {
        while under >= environment.visible && under > 0 {
            under -= environment.visible;
            environment = self.region.frames[environment.frame.ok_or(Wrong::Malformed)?.0].parent;
        }
        environment.visible -= under;
        Ok(environment)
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
                Form::Sort(class, site) => {
                    return Ok(Value::Sort(class, self.sort_level(run, instance, site)?));
                }
                Form::FunctionType { .. } => {
                    return Ok(Value::FunctionType(self.region.closure(closure)));
                }
                Form::Function { .. } => return Ok(Value::Function(self.region.closure(closure))),
                Form::TupleType { .. } => {
                    return Ok(Value::TupleType(self.region.closure(closure)));
                }
                Form::Tuple { fields } => {
                    let given = self.region.reserve(fields.len());
                    for (position, field) in fields.iter().enumerate() {
                        let value = self.argument(run, instance, field, environment)?;
                        self.region.give(given.start + position as u32, value);
                    }
                    return Ok(self.region.tuple(given));
                }
                Form::Projection { value, field } => {
                    let value =
                        self.nested(|state| state.evaluate(run, instance, value, environment))?;
                    return self.project(run, value, field);
                }
                Form::Sequence { statements, .. } => {
                    let frame = self.region.frame(environment, statements.slots() as usize);
                    self.sequence_from(run, closure, frame, 0, statements.start(), None)?
                }
                Form::Cast {
                    from,
                    to,
                    proof,
                    value,
                } => {
                    let node = crate::value::CastNode {
                        from: self.argument(run, instance, from, environment)?,
                        to: self.argument(run, instance, to, environment)?,
                        value: self.argument(run, instance, value, environment)?,
                        proof: Some(self.argument(run, instance, proof, environment)?),
                    };
                    return Ok(self.region.cast(node));
                }
                Form::Ap {
                    family,
                    left,
                    right,
                    proof,
                } => {
                    let node = crate::value::ApNode {
                        family: self.argument(run, instance, family, environment)?,
                        left: self.argument(run, instance, left, environment)?,
                        right: self.argument(run, instance, right, environment)?,
                        proof: self.argument(run, instance, proof, environment)?,
                    };
                    return Ok(self.region.ap(node));
                }
                Form::Unknown { unknown, under } => {
                    let environment = self.outside(environment, under)?;
                    match run.solution(unknown) {
                        Some(solution) => Step::Enter(ClosureNode {
                            instance,
                            term: solution,
                            environment,
                        }),
                        None => {
                            let flexible = self.region.flexibles.push(FlexibleNode {
                                unknown,
                                environment,
                                solved: None,
                            });
                            return Ok(Value::Unknown(Flexible(flexible)));
                        }
                    }
                }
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

    /// A sequence from one of its statements on: each statement is
    /// evaluated into its names, in a loop, and the result goes on.
    /// `closure` is the sequence in the environment around it, `frame`
    /// holds its names, of which `given` have their values, and `taken`
    /// is the value of the statement at `cursor` where it is known
    /// already. A statement that takes apart a value which waits stops
    /// the sequence there, as a neutral.
    fn sequence_from<R: Run<'s, Unknown = U>>(
        &mut self,
        run: &R,
        closure: ClosureNode,
        frame: Frame,
        mut given: u32,
        mut cursor: StatementCursor,
        mut taken: Option<Value<U>>,
    ) -> Result<Step<U>, Wrong> {
        let ClosureNode {
            instance,
            term,
            environment,
        } = closure;
        let Form::Sequence { statements, result } = self.form(run, instance, term) else {
            return Err(Wrong::Malformed);
        };
        let slots = statements.slots();
        let start = self.region.frames[frame.0].start;
        while let Some((statement, next)) = statements.read(cursor) {
            let inside = Environment::of(environment, frame, given);
            let written = match statement {
                SequenceStatement::Bind { value, .. }
                | SequenceStatement::Open { value, .. }
                | SequenceStatement::Take { value, .. } => value,
            };
            self.step()?;
            let value = match taken.take() {
                Some(value) => value,
                None => self.nested(|state| state.evaluate(run, instance, written, inside))?,
            };
            match statement {
                SequenceStatement::Bind { .. } => {
                    self.region.give(start + given, value);
                    given += 1;
                }
                SequenceStatement::Open { names, .. } => {
                    let fields = names.len() as u32;
                    for field in 0..fields {
                        let projected = self.project(run, value, field)?;
                        self.region.give(start + given + field, projected);
                    }
                    given += fields;
                }
                SequenceStatement::Take {
                    constructor,
                    names,
                    hypotheses,
                    others,
                    default,
                    ..
                } => {
                    let fields = (names.len() - hypotheses.len()) as u32;
                    let rigid = match self.force(run, value)? {
                        Value::Rigid(rigid) => self.region.rigids[rigid.0],
                        stuck => {
                            let stopped = self.region.closure(ClosureNode {
                                instance,
                                term,
                                environment: inside,
                            });
                            return self
                                .eliminated(stuck, Elimination::Take(stopped, cursor.word()));
                        }
                    };
                    let Some(Declaration::Constructor { number, .. }) =
                        self.declaration(run, rigid.global, Part::Kind)
                    else {
                        return Err(Wrong::Malformed);
                    };
                    let arguments = rigid.arguments.unwrap_or(Arguments::NONE);
                    if number != constructor {
                        let branch = others.get(number).or(default).ok_or(Wrong::Malformed)?;
                        let form = self.branch_form(run, instance, branch);
                        return Ok(Step::Enter(
                            self.under_fields(run, instance, form, inside, arguments)?,
                        ));
                    }
                    // The fields are the last arguments: the parameters
                    // of the type come before them.
                    let parameters = arguments
                        .count
                        .checked_sub(fields)
                        .ok_or(Wrong::Malformed)?;
                    for field in 0..fields {
                        let value = self.region.value(arguments.start + parameters + field);
                        self.region
                            .give(start + given + field, value.ok_or(Wrong::Malformed)?);
                    }
                    given += fields;
                    self.hypotheses(run, instance, environment, frame, given, hypotheses)?;
                    given += hypotheses.len() as u32;
                }
            }
            cursor = next;
        }
        if given != slots {
            return Err(Wrong::Malformed);
        }
        Ok(Step::Enter(ClosureNode {
            instance,
            term: result,
            environment: Environment::of(environment, frame, slots),
        }))
    }

    /// A sequence that stopped at a statement, taken up now that the
    /// value the statement takes apart is known: the names bound before
    /// the statement are copied into a frame of its own, since the frame
    /// they stand in may be taken up again at another value. O(those
    /// names) beside the statements that follow.
    fn sequence_taken_up<R: Run<'s, Unknown = U>>(
        &mut self,
        run: &R,
        stopped: ClosureNode,
        cursor: u32,
        value: Value<U>,
    ) -> Result<Step<U>, Wrong> {
        let Form::Sequence { statements, .. } = self.form(run, stopped.instance, stopped.term)
        else {
            return Err(Wrong::Malformed);
        };
        let given = self.names_before(run, stopped, cursor)?;
        let cursor = statements.at(cursor);
        // The environment of the names bound before is the frame of the
        // sequence with those names visible, or, with none, the
        // environment around the sequence.
        let (outside, before) = if given == 0 {
            (stopped.environment, 0)
        } else {
            let frame = stopped.environment.frame.ok_or(Wrong::Malformed)?;
            let node = self.region.frames[frame.0];
            (node.parent, node.start)
        };
        let frame = self.region.frame(outside, statements.slots() as usize);
        let start = self.region.frames[frame.0].start;
        for name in 0..given {
            let bound = self.region.value(before + name).ok_or(Wrong::Malformed)?;
            self.region.give(start + name, bound);
        }
        let closure = ClosureNode {
            environment: outside,
            ..stopped
        };
        self.sequence_from(run, closure, frame, given, cursor, Some(value))
    }

    /// How many names the statements of a sequence bind before the
    /// statement at a cursor. O(those statements).
    pub(crate) fn names_before<R: Run<'s, Unknown = U>>(
        &self,
        run: &R,
        sequence: ClosureNode,
        cursor: u32,
    ) -> Result<u32, Wrong> {
        let Form::Sequence { statements, .. } = self.form(run, sequence.instance, sequence.term)
        else {
            return Err(Wrong::Malformed);
        };
        let cursor = statements.at(cursor);
        let mut names = 0;
        let mut at = statements.start();
        while at != cursor {
            let (statement, next) = statements.read(at).ok_or(Wrong::Malformed)?;
            names += statement.slots();
            at = next;
        }
        Ok(names)
    }

    /// A branch of a block read at an instance.
    pub(crate) fn branch_form<'a, R: Run<'s, Unknown = U>>(
        &self,
        run: &'a R,
        instance: Instance,
        branch: luminus_terms::Branch,
    ) -> BranchForm<'a>
    where
        's: 'a,
    {
        match self.block(instance) {
            None => run.root().branch_form(branch),
            Some(block) => block.branch_form(branch),
        }
    }

    /// The body of a branch on a value written with a constructor: its
    /// fields are the last arguments, the parameters of the type coming
    /// before them.
    fn under_fields<R: Run<'s, Unknown = U>>(
        &mut self,
        run: &R,
        instance: Instance,
        form: luminus_terms::BranchForm<'_>,
        environment: Environment,
        arguments: Arguments,
    ) -> Result<ClosureNode, Wrong> {
        let fields = (form.names.len() - form.hypotheses.len()) as u32;
        let parameters = arguments
            .count
            .checked_sub(fields)
            .ok_or(Wrong::Malformed)?;
        Ok(ClosureNode {
            instance,
            term: form.body,
            environment: self.under_names(
                run,
                instance,
                environment,
                arguments.start + parameters,
                form,
            )?,
        })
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
            Form::Application { .. }
            | Form::Match { .. }
            | Form::Projection { .. }
            | Form::Cast { .. }
            | Form::Ap { .. }
            | Form::Sequence { .. } => {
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
        match self
            .declaration(run, global, Part::Kind)
            .ok_or(Wrong::Undeclared)?
        {
            Declaration::Definition { .. } | Declaration::Declared { .. } => {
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
            Value::Unknown(flexible) => (Head::Unknown(flexible), None),
            Value::Neutral(neutral) => (self.region.neutrals[neutral.0].head, Some(neutral)),
            // What a member with no body gives: the caller saw that it
            // is no constructor and no former.
            Value::Rigid(rigid) => (Head::Member(rigid), None),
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
                let (_, count, Some(body)) = self.shape(run, closure)? else {
                    return Err(Wrong::Malformed);
                };
                if count != arguments.count as usize {
                    return Err(Wrong::Malformed);
                }
                let frame = self.region.frame_over(closure.environment, arguments.start);
                Ok(Step::Enter(ClosureNode {
                    instance: closure.instance,
                    term: body,
                    environment: Environment::of(closure.environment, frame, arguments.count),
                }))
            }
            Value::Rigid(rigid) => {
                let node = self.region.rigids[rigid.0];
                if node.arguments.is_some() {
                    // What a declared function gave is called.
                    return match self.has_no_body(run, node.global) {
                        true => self.eliminated(Value::Rigid(rigid), Elimination::Apply(arguments)),
                        false => Err(Wrong::Malformed),
                    };
                }
                Ok(Step::Done(self.region.rigid(RigidNode {
                    arguments: Some(arguments),
                    ..node
                })))
            }
            stuck => self.eliminated(stuck, Elimination::Apply(arguments)),
        }
    }

    /// What a function comes to at its arguments.
    pub(crate) fn applied<R: Run<'s, Unknown = U>>(
        &mut self,
        run: &R,
        function: Value<U>,
        arguments: Arguments,
    ) -> Result<Value<U>, Wrong> {
        let step = self.apply(run, function, arguments)?;
        self.finish(run, step)
    }

    /// How many parameters a former has, as it states. O(1).
    pub(crate) fn parameters<R: Run<'s, Unknown = U>>(
        &self,
        run: &R,
        former: Global,
    ) -> Result<u32, Wrong> {
        match self.declaration(run, former, Part::Kind) {
            Some(Declaration::Former { parameters, .. }) => Ok(parameters),
            _ => Err(Wrong::Malformed),
        }
    }

    /// The field of that number of a value: the field itself where the
    /// value is a tuple or a constructor with its arguments, in O(1), and
    /// otherwise the neutral that waits on the value.
    pub(crate) fn project<R: Run<'s, Unknown = U>>(
        &mut self,
        run: &R,
        value: Value<U>,
        field: u32,
    ) -> Result<Value<U>, Wrong> {
        let (fields, skipped) = match self.force(run, value)? {
            Value::Tuple(tuple) => (self.region.tuples[tuple.0].fields, 0),
            Value::Rigid(handle) => {
                let rigid = self.region.rigids[handle.0];
                let Some(Declaration::Constructor { former, .. }) =
                    self.declaration(run, rigid.global, Part::Kind)
                else {
                    // A field of what a declared function gives waits.
                    if !self.has_no_body(run, rigid.global) {
                        return Err(Wrong::Malformed);
                    }
                    let waiting = Value::Rigid(handle);
                    return match self.eliminated(waiting, Elimination::Project(field))? {
                        Step::Done(value) => Ok(value),
                        Step::Enter(_) => Err(Wrong::Malformed),
                    };
                };
                let former = Global {
                    source: rigid.global.source,
                    member: former,
                };
                let parameters = self.parameters(run, former)?;
                (rigid.arguments.unwrap_or(Arguments::NONE), parameters)
            }
            stuck => {
                return match self.eliminated(stuck, Elimination::Project(field))? {
                    Step::Done(value) => Ok(value),
                    Step::Enter(_) => Err(Wrong::Malformed),
                };
            }
        };
        let position = skipped.checked_add(field).ok_or(Wrong::Malformed)?;
        if position >= fields.count {
            return Err(Wrong::Malformed);
        }
        self.region
            .value(fields.start + position)
            .ok_or(Wrong::Malformed)
    }

    /// Whether a member is declared with no body: a declared function or
    /// value, which nothing opens, and no constructor and no former.
    pub(crate) fn has_no_body<R: Run<'s, Unknown = U>>(&mut self, run: &R, global: Global) -> bool {
        matches!(
            self.declaration(run, global, Part::Kind),
            Some(Declaration::External { .. } | Declaration::Declared { .. })
        )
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
            Value::Rigid(handle) => {
                let rigid = self.region.rigids[handle.0];
                let Some(Declaration::Constructor { number, .. }) =
                    self.declaration(run, rigid.global, Part::Kind)
                else {
                    // A `match` on what a declared function gives waits.
                    if !self.has_no_body(run, rigid.global) {
                        return Err(Wrong::Malformed);
                    }
                    let made = made.unwrap_or_else(|| self.region.closure(closure));
                    return self.eliminated(Value::Rigid(handle), Elimination::Match(made));
                };
                let branch = self.branch(run, closure, Arm::Constructor(number))?;
                let given = rigid.arguments.unwrap_or(Arguments::NONE);
                // The default branch binds no field.
                Ok(Step::Enter(self.under_fields(
                    run,
                    closure.instance,
                    branch,
                    closure.environment,
                    given,
                )?))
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
                Value::Unknown(flexible) => match self.solved(run, flexible)? {
                    Some(solved) => solved,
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

    /// The value of the solution of an unknown in its environment, once it
    /// is solved. Computed once for each node.
    fn solved<R: Run<'s, Unknown = U>>(
        &mut self,
        run: &R,
        flexible: Flexible<U>,
    ) -> Result<Option<Value<U>>, Wrong> {
        let node = self.region.flexibles[flexible.0];
        if node.solved.is_some() {
            return Ok(node.solved);
        }
        let Some(solution) = run.solution(node.unknown) else {
            return Ok(None);
        };
        let root = self.root;
        let value = self.nested(|state| state.evaluate(run, root, solution, node.environment))?;
        self.region.solve(flexible, value);
        Ok(Some(value))
    }

    /// A neutral with its head opened one step: the body of the definition
    /// or the solution of the unknown, under the neutral's eliminations.
    /// None where the head is a variable, an unsolved unknown or a
    /// definition whose body is not written yet. Computed once for each
    /// neutral.
    pub(crate) fn unfolded<R: Run<'s, Unknown = U>>(
        &mut self,
        run: &R,
        neutral: Neutral<U>,
    ) -> Result<Option<Value<U>>, Wrong> {
        let node = self.region.neutrals[neutral.0];
        if node.unfolded.is_some() {
            return Ok(node.unfolded);
        }
        if let (Some(of), Some(Elimination::Apply(arguments))) = (node.of, node.elimination)
            && let crate::value::NeutralNode {
                head: Head::Definition { global, .. },
                of: None,
                elimination: None,
                ..
            } = self.region.neutrals[of.0]
            && self.waits_on_a_piece(run, global, arguments)?
        {
            return Ok(None);
        }
        let opened = match (node.of, node.head) {
            (Some(of), _) => self.nested(|state| state.unfolded(run, of))?,
            (None, Head::Local(local)) => self.opened_local(local),
            (None, Head::Unknown(flexible)) => self.solved(run, flexible)?,
            // A cast computes by rules that compare (`cast.rs`), which
            // keep what they find in this cell.
            (None, Head::Cast(_) | Head::Ap(_) | Head::Member(_)) => None,
            // A call of an action never reduces.
            (None, Head::Definition { global, .. }) if self.is_action(run, global) => None,
            // Nor does a lemma: what uses it depends on its type alone.
            (None, Head::Definition { global, .. }) if self.gives_proof(run, global) => None,
            // Nor does a definition of the block in work whose cycle of
            // calls is not whole: it is not known to end yet.
            (None, Head::Definition { global, .. })
                if self.block_of(global).is_none() && !run.whole(global.member) =>
            {
                None
            }
            (None, Head::Definition { global, at, site }) => {
                match self.declaration(run, global, Part::Body) {
                    Some(Declaration::Definition { body, .. }) => {
                        let instance = self.instance_of(run, global, at, site)?;
                        Some(self.nested(|state| {
                            state.evaluate(run, instance, body, Environment::EMPTY)
                        })?)
                    }
                    Some(Declaration::Declared { .. }) => None,
                    _ => return Err(Wrong::Malformed),
                }
            }
        };
        let Some(opened) = opened else {
            return Ok(None);
        };
        let value = match node.elimination {
            None => opened,
            Some(elimination) => self.eliminate_value(run, opened, elimination)?,
        };
        self.region.unfold(neutral, value);
        Ok(Some(value))
    }

    /// Whether a call of a definition does not unfold: an argument at a
    /// parameter its list names is a projection or an application of a
    /// variable that waits (`language/syntax.md`, Termination). A call
    /// goes down by such an argument without taking a constructor apart,
    /// so opening it would open the next call, and the one after, with
    /// no end. O(the parameters the list names), and the head of each of
    /// those arguments.
    fn waits_on_a_piece<R: Run<'s, Unknown = U>>(
        &mut self,
        run: &R,
        global: Global,
        arguments: Arguments,
    ) -> Result<bool, Wrong> {
        let termination = match self.block_of(global) {
            None => run.root().termination(global.member),
            Some(block) => block.termination(global.member),
        };
        let Some(termination) = termination else {
            return Ok(false);
        };
        for measure in &termination.order {
            let luminus_terms::Measure::Parameter(position) = *measure else {
                continue;
            };
            if position >= arguments.count {
                continue;
            }
            let Some(argument) = self.region.value(arguments.start + position) else {
                continue;
            };
            let Value::Neutral(neutral) = self.nested(|state| state.weak_head(run, argument))?
            else {
                continue;
            };
            let node = self.region.neutrals[neutral.0];
            if matches!(node.head, Head::Local(_))
                && matches!(
                    node.elimination,
                    Some(Elimination::Project(_) | Elimination::Apply(_))
                )
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// What an elimination comes to on a value.
    pub(crate) fn eliminate_value<R: Run<'s, Unknown = U>>(
        &mut self,
        run: &R,
        value: Value<U>,
        elimination: Elimination,
    ) -> Result<Value<U>, Wrong> {
        let step = match elimination {
            Elimination::Apply(arguments) => self.apply(run, value, arguments)?,
            Elimination::Match(made) => {
                let closure = self.region.closures[made.0];
                self.scrutinize(run, value, closure, Some(made))?
            }
            Elimination::Take(stopped, cursor) => {
                let stopped = self.region.closures[stopped.0];
                self.sequence_taken_up(run, stopped, cursor, value)?
            }
            Elimination::Project(field) => Step::Done(self.project(run, value, field)?),
        };
        self.finish(run, step)
    }

    /// The value with definitions and bindings opened until its head is
    /// none.
    pub(crate) fn weak_head<R: Run<'s, Unknown = U>>(
        &mut self,
        run: &R,
        mut value: Value<U>,
    ) -> Result<Value<U>, Wrong> {
        loop {
            value = self.force(run, value)?;
            let opened = match value {
                Value::Neutral(neutral) => self.unfolded(run, neutral)?,
                Value::Local(local) => self.opened_local(local),
                _ => None,
            };
            match opened {
                Some(opened) => value = opened,
                None => return Ok(value),
            }
            self.step()?;
        }
    }

    /// The unknown at the head of a forced value, if one is.
    pub(crate) fn flexible(&self, value: Value<U>) -> Option<U> {
        match value {
            Value::Unknown(flexible) => Some(self.region.flexibles[flexible.0].unknown),
            Value::Neutral(neutral) => match self.region.neutrals[neutral.0].head {
                Head::Unknown(flexible) => Some(self.region.flexibles[flexible.0].unknown),
                _ => None,
            },
            _ => None,
        }
    }
}

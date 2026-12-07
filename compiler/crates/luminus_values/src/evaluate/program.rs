//! What the program says, read for evaluation: the blocks a check reads
//! and their sources, the declarations of their members, the mentions
//! of members and the instances they are read under, the levels of the
//! sorts they write, the forms of terms at an instance, the branches of
//! a case, and the variables of an environment.
//!
//! One evaluator reads the terms of the block in work, a builder, and
//! those of every frozen block it reaches: a closure names its instance,
//! and the instance its block.
//!
//! An instance is a path of mention sites from the block in work, so a
//! level is a path too, and one path is one level whatever read it
//! (`levels.rs`).
//!
//! Time: O(1) for a declaration, a form or a mention once resolved; a
//! level or an instance, O(depth) lookups, the depth being that of the
//! path; a variable, one step for each frame between it and its binder.

use crate::evaluate::state::{SourceNode, State};
use crate::levels::{Found, Level, LevelNode, Parts};
use crate::limits::Wrong;
use crate::value::{
    Arguments, ClosureNode, Elimination, Environment, Global, Instance, InstanceNode, Mention,
    Source, Value,
};
use luminus_terms::Atom;
use luminus_terms::Member;
use luminus_terms::TermBuilder;
use luminus_terms::Unknown;
use luminus_terms::{
    Among, Binder, Block, CaseAt, ConstructorNumber, Declaration, Depth, Form, Index, Kind, Kinded,
    Read, Site, Taker, Target, Term,
};
use std::fmt::Debug;
use std::sync::Arc;

/// What is known of the kind of a function type.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kinding {
    Is(Kind),
    /// The least kind so far, of a function type that reads a `type` of
    /// the block that lacks constructors, and the unknown that stands
    /// for the kind.
    Least(crate::readings::Least<Kind>, Unknown),
    /// The unknown the kind waits on.
    Waits(Unknown),
}

/// The arms of a case (`State::case_arms`): each constructor it names,
/// its rest's among them, in order, with how many fields its arm binds,
/// its hypotheses aside; its motive; and its default branch.
#[derive(Clone, Debug)]
pub struct CaseArms {
    pub named: Vec<(ConstructorNumber, usize)>,
    pub motive: luminus_terms::Branch,
    pub default: Option<luminus_terms::Branch>,
}

impl<'s> State<'s> {
    #[inline]
    pub(super) fn block(&self, instance: Instance) -> Option<&'s Block> {
        self.sources[self.region.instances[instance.0].source.0 as usize]
            .block
            .map(|block| &**block)
    }

    /// The value of a binding, for a rule that reads it. None for a
    /// variable.
    #[inline]
    pub fn opened_local(&mut self, local: crate::value::Local) -> Option<Value> {
        let node = &mut self.region.locals[local.0];
        if node.refined {
            self.region.read_refined(Some(local));
        }
        self.region.locals[local.0].value
    }

    /// Whether a definition is stated or known to be an action: one that
    /// is not decided yet is read as none.
    pub(super) fn is_action(&self, work: &TermBuilder<'s>, global: Global) -> bool {
        match self.sources[global.source.0 as usize].block {
            None => {
                self.region.read_position();
                work.acts(global.member)
                    .is_some_and(luminus_terms::Acts::is_action)
            }
            Some(block) => block
                .acts(global.member)
                .is_some_and(luminus_terms::Acts::is_action),
        }
    }

    /// Whether a definition is a function the checker runs: its body is
    /// a function of that kind, which the function states whatever way
    /// its declared type is written. O(1), and nothing is evaluated.
    pub fn runs_in_checker(&self, work: &TermBuilder<'s>, mention: crate::value::Mention) -> bool {
        let Some((_, body)) = self
            .declaration(work, mention.global())
            .and_then(Declaration::definition)
        else {
            return false;
        };
        matches!(
            self.form(work, mention.reading(), body).function(),
            Some((
                luminus_terms::Kinded::Is(luminus_terms::Kind::Checked),
                _,
                _
            ))
        )
    }

    /// Whether a member is stated to give a proof at any arguments. O(1).
    #[inline]
    pub fn gives_proof(&self, work: &TermBuilder<'s>, global: Global) -> bool {
        match self.sources[global.source.0 as usize].block {
            None => work.gives_proof(global.member),
            Some(block) => block.gives_proof(global.member),
        }
    }

    /// Whether a definition is stated to unfold only on closed arguments
    /// (`language/theory.md`, Conversion and equality). O(1).
    #[inline]
    pub fn only_when_closed(&self, work: &TermBuilder<'s>, global: Global) -> bool {
        match self.sources[global.source.0 as usize].block {
            None => work.only_when_closed(global.member),
            Some(block) => block.only_when_closed(global.member),
        }
    }

    /// Whether a declared member is stated to give a result that names
    /// no value at any arguments (`Read::names_no_value`). O(1).
    #[inline]
    pub fn names_no_value(&self, work: &TermBuilder<'s>, global: Global) -> bool {
        match self.sources[global.source.0 as usize].block {
            None => work.names_no_value(global.member),
            Some(block) => block.names_no_value(global.member),
        }
    }

    /// A reading of a block that no block of the program imports: the
    /// types the rules write themselves (`equality.rs`). The block is one
    /// source of the check, however often it is asked. O(those blocks),
    /// which are a handful.
    pub fn reading_of(&mut self, block: &'s Arc<Block>) -> Result<Instance, Wrong> {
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
    #[inline]
    pub fn block_at(&self, source: Source) -> Option<&'s Arc<Block>> {
        self.sources[source.0 as usize].block
    }

    /// The block of a member; none for the block in work.
    #[inline]
    pub fn block_of(&self, global: Global) -> Option<&'s Arc<Block>> {
        self.sources[global.source.0 as usize].block
    }

    /// The mention an instance is read under; none for the block in work.
    #[inline]
    pub fn under(&self, instance: Instance) -> Option<(Instance, Option<Site>)> {
        self.region.instances[instance.0].under
    }

    pub fn form<'a>(
        &self,
        work: &'a TermBuilder<'s>,
        instance: Instance,
        term: Term,
    ) -> Form<'a, Unknown>
    where
        's: 'a,
    {
        match self.block(instance) {
            None => work.form(term),
            Some(block) => block.form(term).with_unknown(|never| match never {}),
        }
    }

    /// The case at a cursor of the sequence of a closure, or the
    /// `match` a closure is. O(1).
    pub fn case_at<'a>(
        &self,
        work: &'a TermBuilder<'s>,
        closure: ClosureNode,
        cursor: u32,
    ) -> Result<CaseAt<'a>, Wrong>
    where
        's: 'a,
    {
        self.form(work, closure.instance, closure.term)
            .case_at(cursor)
            .ok_or(Wrong::malformed())
    }

    /// The kind of a function or of a function type, how many binders it
    /// has, and its body or its result. A tuple type has its fields for
    /// binders and nothing under them.
    pub fn shape(
        &self,
        work: &TermBuilder<'s>,
        closure: ClosureNode,
    ) -> Result<(Kinded<Unknown>, usize, Option<Term>), Wrong> {
        match self.form(work, closure.instance, closure.term) {
            Form::TupleType { binders } => Ok((Kinded::Is(Kind::Runs), binders.len(), None)),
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
            Form::Variable(_)
            | Form::Mention(..)
            | Form::Sort(..)
            | Form::Application { .. }
            | Form::Sequence { .. }
            | Form::Match(..)
            | Form::Tuple { .. }
            | Form::Projection { .. }
            | Form::Primitive { .. }
            | Form::Cast { .. }
            | Form::Decided { .. }
            | Form::Ap { .. }
            | Form::Number { .. }
            | Form::Offset { .. }
            | Form::List { .. }
            | Form::Unknown { .. } => Err(Wrong::malformed()),
        }
    }

    pub fn binder(
        &self,
        work: &TermBuilder<'s>,
        closure: ClosureNode,
        position: usize,
    ) -> Result<Binder, Wrong> {
        match self.form(work, closure.instance, closure.term) {
            Form::FunctionType { binders, .. }
            | Form::Function { binders, .. }
            | Form::TupleType { binders }
                if position < binders.len() =>
            {
                Ok(binders.get(position))
            }
            Form::Variable(_)
            | Form::Mention(..)
            | Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::Function { .. }
            | Form::Application { .. }
            | Form::Sequence { .. }
            | Form::Match(..)
            | Form::TupleType { .. }
            | Form::Tuple { .. }
            | Form::Projection { .. }
            | Form::Primitive { .. }
            | Form::Cast { .. }
            | Form::Decided { .. }
            | Form::Ap { .. }
            | Form::Number { .. }
            | Form::Offset { .. }
            | Form::List { .. }
            | Form::Unknown { .. } => Err(Wrong::malformed()),
        }
    }

    /// The text of a name of the block a closure reads.
    pub fn text<'a>(
        &self,
        work: &'a TermBuilder<'s>,
        closure: ClosureNode,
        name: luminus_terms::Name,
    ) -> &'a str
    where
        's: 'a,
    {
        match self.block(closure.instance) {
            None => work.text(name),
            Some(block) => block.text(name),
        }
    }

    /// The case at a cursor of a sequence stopped there taken at the value
    /// of a constructor of a number over `fields` fields: its branch, or
    /// the rest of its sequence, or its default branch. A branch of its
    /// own, or its rest, that binds another number of fields than the
    /// value gives is malformed, as the value is of another type than the
    /// case takes apart. O(1) beside what the arm computes.
    ///
    /// # Errors
    ///
    /// `Malformed` for such an arm, and at the bound of the check.
    pub fn case_taken(
        &mut self,
        work: &TermBuilder<'s>,
        (stopped, cursor): (crate::value::Closure, u32),
        (number, fields): (ConstructorNumber, usize),
        value: Value,
    ) -> Result<Value, Wrong> {
        let closure = self.region.closures[stopped.0];
        let binds = match self.case_at(work, closure, cursor)?.taker(number) {
            Taker::Rest(rest) => Some(rest.names.len() - rest.hypotheses.len()),
            Taker::Own(branch) => Some(self.branch_form(work, closure.instance, branch).fields()),
            // The default branch binds no field, whatever the value gives.
            Taker::Default(_) | Taker::Unreached => None,
        };
        if binds.is_some_and(|binds| binds != fields) {
            return Err(Wrong::malformed());
        }
        self.eliminate_value(work, value, Elimination::Case(stopped, cursor))
    }

    /// The arms of the case at a cursor of the sequence of a closure, or
    /// of the `match` a closure is (`CaseArms`). The proof a case on a
    /// quotient holds is no arm of these: no value reads it. O(the
    /// branches).
    pub fn case_arms(
        &self,
        work: &TermBuilder<'s>,
        closure: ClosureNode,
        cursor: u32,
    ) -> Result<CaseArms, Wrong> {
        let case = self.case_at(work, closure, cursor)?;
        let mut named: Vec<(ConstructorNumber, usize)> = case
            .own()
            .map(|(number, branch)| {
                let form = self.branch_form(work, closure.instance, branch);
                (number, form.fields())
            })
            .collect();
        if let Some(rest) = case.rest() {
            let at = named.partition_point(|(number, _)| *number < rest.constructor);
            let fields = rest.names.len() - rest.hypotheses.len();
            named.insert(at, (rest.constructor, fields));
        }
        Ok(CaseArms {
            named,
            motive: case.motive(),
            default: case.default(),
        })
    }

    /// The body of a branch of the case at a cursor of the sequence of a
    /// closure, or of the `match` a closure is, at values for the names it
    /// binds.
    #[inline]
    pub fn enter_branch(
        &mut self,
        work: &TermBuilder<'s>,
        closure: ClosureNode,
        branch: luminus_terms::Branch,
        values: &[Value],
    ) -> Result<Value, Wrong> {
        let body = self.branch_body(work, closure, branch, values)?;
        self.evaluate(work, body.instance, body.term, body.environment)
    }

    /// The body of a branch of the case at a cursor of the sequence of a
    /// closure, or of the `match` a closure is, with the environment of
    /// values for the fields it binds and of new variables for its
    /// hypotheses, not evaluated.
    pub fn branch_body(
        &mut self,
        work: &TermBuilder<'s>,
        closure: ClosureNode,
        branch: luminus_terms::Branch,
        values: &[Value],
    ) -> Result<ClosureNode, Wrong> {
        let form = self.branch_form(work, closure.instance, branch);
        if form.names.len() - form.hypotheses.len() != values.len() {
            return Err(Wrong::malformed());
        }
        let given = self.region.reserve(values.len());
        for (position, value) in values.iter().enumerate() {
            self.region.give(given, position as u32, *value);
        }
        let environment =
            self.under_names(work, closure.instance, closure.environment, given, form)?;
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
    pub fn under_names(
        &mut self,
        work: &TermBuilder<'s>,
        instance: Instance,
        outside: Environment,
        fields: Arguments,
        form: luminus_terms::BranchForm<'_>,
    ) -> Result<Environment, Wrong> {
        let names = form.names.len() as u32;
        let count = names - form.hypotheses.len() as u32;
        if form.hypotheses.is_empty() {
            let frame = self.region.frame_over(outside, fields);
            return Ok(Environment::of(outside, frame, count));
        }
        let frame = self.region.frame(outside, names as usize);
        for field in 0..count {
            let value = self
                .region
                .argument(fields, field)
                .ok_or(Wrong::malformed())?;
            self.region.give_in_frame(frame, field, value);
        }
        self.hypotheses(work, instance, outside, frame, count, form.hypotheses)?;
        Ok(Environment::of(outside, frame, names))
    }

    /// Gives the values of a frame after its first `before` a new
    /// variable for each hypothesis, of the type stated for it under the
    /// values before it.
    pub(super) fn hypotheses(
        &mut self,
        work: &TermBuilder<'s>,
        instance: Instance,
        outside: Environment,
        frame: crate::value::Frame,
        before: u32,
        types: luminus_terms::Terms<'_>,
    ) -> Result<(), Wrong> {
        for (position, type_) in types.iter().enumerate() {
            let at = before + position as u32;
            let inside = Environment::of(outside, frame, at);
            let type_ = self.argument(work, instance, type_, inside)?;
            let variable = self.region.local(type_);
            self.region.give_in_frame(frame, at, variable.into());
        }
        Ok(())
    }

    /// The value of a branch of the block in work at values for its
    /// fields, with new variables for its hypotheses.
    pub fn branch_at(
        &mut self,
        work: &TermBuilder<'s>,
        branch: luminus_terms::Branch,
        environment: Environment,
        fields: &[Value],
    ) -> Result<Value, Wrong> {
        let instance = self.root;
        let form = self.branch_form(work, instance, branch);
        if form.fields() != fields.len() {
            return Err(Wrong::malformed());
        }
        let given = self.region.reserve(fields.len());
        for (position, value) in fields.iter().enumerate() {
            self.region.give(given, position as u32, *value);
        }
        let inside = self.under_names(work, instance, environment, given, form)?;
        self.evaluate(work, instance, form.body, inside)
    }

    /// The free range of the term of a closure.
    #[inline]
    pub(crate) fn free_range(&self, work: &TermBuilder<'s>, closure: ClosureNode) -> Depth {
        match self.block(closure.instance) {
            None => work.free_range(closure.term),
            Some(block) => block.free_range(closure.term),
        }
    }

    /// Whether two closures read one term of one block.
    #[inline]
    pub fn same_term(&self, left: ClosureNode, right: ClosureNode) -> bool {
        let source = |closure: ClosureNode| self.region.instances[closure.instance.0].source;
        left.term == right.term && self.same_block(source(left), source(right))
    }

    /// What tells the block of a source apart from every other block:
    /// two sources of one block have one key, as `same_block` has it.
    /// The key is the place of the block and orders nothing; zero for the
    /// block in work. O(1).
    #[inline]
    pub fn block_key(&self, source: Source) -> usize {
        match self.sources[source.0 as usize].block {
            None => 0,
            Some(block) => Arc::as_ptr(block) as usize,
        }
    }

    #[inline]
    fn same_block(&self, left: Source, right: Source) -> bool {
        match (
            self.sources[left.0 as usize].block,
            self.sources[right.0 as usize].block,
        ) {
            (None, None) => true,
            (Some(left), Some(right)) => Arc::ptr_eq(left, right),
            _ => false,
        }
    }

    /// Whether a member is of the block in work.
    #[inline]
    pub fn own(&self, global: Global) -> bool {
        self.sources[global.source.0 as usize].block.is_none()
    }

    #[inline]
    pub fn same_global(&self, left: Global, right: Global) -> bool {
        left.member == right.member && self.same_block(left.source, right.source)
    }

    /// The member a mention names. O(1); the first reading of a slot of a
    /// block's imports adds the block it names to those of the check.
    #[inline]
    // tidy(decides global): the result type of a function, no member paired
    pub fn resolve(
        &mut self,
        work: &TermBuilder<'s>,
        instance: Instance,
        target: Target,
    ) -> Global {
        let source = self.region.instances[instance.0].source;
        self.resolve_in(work, source, target)
    }

    /// The member a target of a block names, the block read as its
    /// source. O(1) once resolved.
    // tidy(decides global): the member a target of a block names
    pub(crate) fn resolve_in(
        &mut self,
        work: &TermBuilder<'s>,
        source: Source,
        target: Target,
    ) -> Global {
        let import = match target {
            Target::Own(member) => return Global { source, member },
            Target::Imported(import) => import,
        };
        let node = &self.sources[source.0 as usize];
        if let Some(Some(global)) = node.resolved.get(import.index()) {
            return *global;
        }
        let (block, member) = match node.block {
            None => luminus_terms::Imports::imported(work, import),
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

    /// What a member is. Every read of a member of another block goes
    /// through here and `constructors`.
    #[inline]
    pub fn declaration(&self, work: &TermBuilder<'s>, global: Global) -> Option<Declaration> {
        match self.sources[global.source.0 as usize].block {
            None => {
                self.region.read_position();
                self.declared_here(work, global.member)
            }
            Some(block) => block.declaration(global.member),
        }
    }

    #[inline]
    pub fn constructors(
        &self,
        work: &TermBuilder<'s>,
        former: Global,
    ) -> Vec<luminus_terms::Member> {
        match self.sources[former.source.0 as usize].block {
            None => work.constructors(former.member).to_vec(),
            Some(block) => block.constructors(former.member).to_vec(),
        }
    }

    /// The constructors of a former, each a member of its block.
    /// O(the constructors).
    #[inline]
    // tidy(decides global): the constructors a former's declaration names
    pub fn constructor_globals(&self, work: &TermBuilder<'s>, former: Global) -> Vec<Global> {
        self.constructors(work, former)
            .into_iter()
            .map(|member| Global {
                source: former.source,
                member,
            })
            .collect()
    }

    /// The former of a constructor, a member of its block; none for a
    /// member that is no constructor. O(1).
    #[inline]
    // tidy(decides global): the former a constructor's declaration names
    pub fn former_of(&mut self, work: &TermBuilder<'s>, constructor: Global) -> Option<Global> {
        self.declaration(work, constructor)?
            .constructor()
            .map(|(_, former, _, _)| Global {
                source: constructor.source,
                member: former,
            })
    }

    #[inline]
    pub fn height(&self, work: &TermBuilder<'s>, global: Global) -> u32 {
        match self.sources[global.source.0 as usize].block {
            None => work.height(global.member),
            Some(block) => block.height(global.member),
        }
    }

    /// The declared type of a member as a mention reads it.
    pub fn declared_type(
        &mut self,
        work: &TermBuilder<'s>,
        mention: Mention,
    ) -> Result<Value, Wrong> {
        let declaration = self
            .declaration(work, mention.global())
            .ok_or(Wrong::Undeclared)?;
        self.evaluate(
            work,
            mention.reading(),
            declaration.type_(),
            Environment::EMPTY,
        )
    }

    /// The declared type of a member a rule mentions at no site
    /// (`by_rule`).
    #[inline]
    pub fn type_by_rule(&mut self, work: &TermBuilder<'s>, global: Global) -> Result<Value, Wrong> {
        let mention = self.by_rule(global)?;
        self.declared_type(work, mention)
    }

    pub fn lookup(
        &self,
        mut environment: Environment,
        mut variable: Index,
    ) -> Result<Value, Wrong> {
        loop {
            let at = environment.frame.ok_or(Wrong::malformed())?;
            let frame = self.region.frames[at.0];
            match variable.among(environment.visible) {
                Among::Binder(position) => {
                    return self
                        .region
                        .frame_value(at, position)
                        .ok_or(Wrong::malformed());
                }
                Among::Outside(outside) => variable = outside,
            }
            environment = frame.parent;
        }
    }

    /// An environment with the value at `index` replaced: the frames from
    /// the innermost to the one that holds it are copied, and the frames
    /// outside it are shared. O(the values of the frames copied).
    pub fn replaced(
        &mut self,
        environment: Environment,
        variable: Index,
        value: Value,
    ) -> Result<Environment, Wrong> {
        // The environments down to the one whose frame holds the
        // variable, each with the position it replaces, if it is that one.
        let mut copied = Vec::new();
        let (mut at, mut variable) = (environment, variable);
        loop {
            let frame = self.region.frames[at.frame.ok_or(Wrong::malformed())?.0];
            match variable.among(at.visible) {
                Among::Binder(position) => {
                    copied.push((at, Some(position)));
                    break;
                }
                Among::Outside(outside) => variable = outside,
            }
            copied.push((at, None));
            at = frame.parent;
        }
        let mut parent = self.region.frames[at.frame.ok_or(Wrong::malformed())?.0].parent;
        for (environment, position) in copied.into_iter().rev() {
            let old = environment.frame.ok_or(Wrong::malformed())?;
            let frame = self.region.frame(parent, environment.visible as usize);
            for offset in 0..environment.visible {
                let kept = match position {
                    Some(position) if position == offset => value,
                    _ => self
                        .region
                        .frame_value(old, offset)
                        .ok_or(Wrong::malformed())?,
                };
                self.region.give_in_frame(frame, offset, kept);
            }
            parent = Environment::of(parent, frame, environment.visible);
        }
        Ok(parent)
    }

    /// An environment without its `under` innermost values. O(1) for each
    /// frame it leaves. Where it takes every visible value of a frame the
    /// answer is the environment outside that frame, which is the same
    /// scope (`Environment::of`).
    pub fn outside(
        &self,
        mut environment: Environment,
        mut under: u32,
    ) -> Result<Environment, Wrong> {
        while under >= environment.visible && under > 0 {
            under -= environment.visible;
            environment = self.region.frames[environment.frame.ok_or(Wrong::malformed())?.0].parent;
        }
        environment.visible -= under;
        Ok(environment)
    }
}

impl<'s> State<'s> {
    /// The mention a term writes: the member its target names in the
    /// block of `at`, read under the mention at `site`. O(1) amortized,
    /// and for a site that is a path one lookup for each level of it.
    ///
    /// # Errors
    ///
    /// `Malformed` where the site names another block.
    pub fn mention_of(
        &mut self,
        work: &TermBuilder<'s>,
        at: Instance,
        target: luminus_terms::Target,
        site: Option<Site>,
    ) -> Result<Mention, crate::limits::Wrong> {
        let global = self.resolve(work, at, target);
        let reading = self.instance_of(work, global, at, site)?;
        Ok(Mention { global, reading })
    }

    /// A member mentioned by a rule, at no site: read where the block in
    /// work reads its block with no level raised (`unsited`).
    ///
    /// # Errors
    ///
    /// `Malformed` where the reading found is of another block.
    #[inline]
    pub fn by_rule(&mut self, global: Global) -> Result<Mention, crate::limits::Wrong> {
        let root = self.root;
        self.unsited(global, root)
    }

    /// A member mentioned by a rule at no site under the reading `at`:
    /// that reading for a member of its block, and the reading of the
    /// member's block under `at` with no site otherwise. The reading is
    /// found from the member's own block. O(1) amortized.
    ///
    /// # Errors
    ///
    /// `Malformed` where the reading found is of another block.
    pub fn unsited(
        &mut self,
        global: Global,
        at: Instance,
    ) -> Result<Mention, crate::limits::Wrong> {
        let reading = if self.same_block(global.source, self.region.instances[at.0].source) {
            at
        } else {
            self.instance_under(at, None, global.source)?
        };
        Ok(Mention { global, reading })
    }

    /// The constructors of the former a mention names, each read where
    /// the former is. O(the constructors).
    // tidy(decides global): the constructors a former's declaration names, at its reading
    pub fn constructor_mentions(&self, work: &TermBuilder<'s>, former: Mention) -> Vec<Mention> {
        let sibling = |member: &Member| Mention {
            global: Global {
                source: former.global.source,
                member: *member,
            },
            reading: former.reading,
        };
        match self.block_of(former.global) {
            None => work
                .constructors(former.global.member)
                .iter()
                .map(sibling)
                .collect(),
            Some(block) => block
                .constructors(former.global.member)
                .iter()
                .map(sibling)
                .collect(),
        }
    }

    /// The constructor of that number of the former a mention names,
    /// read where the former is. O(1).
    // tidy(decides global): the constructor a former's declaration names, at its reading
    pub fn constructor_mention(
        &self,
        work: &TermBuilder<'s>,
        former: Mention,
        number: ConstructorNumber,
    ) -> Option<Mention> {
        let member = match self.block_of(former.global) {
            None => number
                .item(work.constructors(former.global.member))
                .copied(),
            Some(block) => number
                .item(block.constructors(former.global.member))
                .copied(),
        }?;
        Some(Mention {
            global: Global {
                source: former.global.source,
                member,
            },
            reading: former.reading,
        })
    }

    /// The former of the constructor a mention names, read where the
    /// constructor is; none for a member that is no constructor. O(1).
    // tidy(decides global): the former a constructor's declaration names, at its reading
    pub(crate) fn former_mention(
        &mut self,
        work: &TermBuilder<'s>,
        constructor: Mention,
    ) -> Option<Mention> {
        let (_, former, _, _) = self
            .declaration(work, constructor.global)
            .and_then(luminus_terms::Declaration::constructor)?;
        Some(Mention {
            global: Global {
                source: constructor.global.source,
                member: former,
            },
            reading: constructor.reading,
        })
    }
}

impl<'s> State<'s> {
    /// The instance under a mention: one for each instance and site, and
    /// for a mention with no site one for each block. `Malformed` where
    /// one site names two blocks.
    fn instance_under(
        &mut self,
        at: Instance,
        site: Option<Site>,
        source: Source,
    ) -> Result<Instance, Wrong> {
        let key = match site {
            Some(site) => (at, site.index() as u32 + 1, 0),
            None => (at, 0, source.0 + 1),
        };
        if let Some(instance) = self.region.instance_keys.get(key) {
            let known = self.region.instances[instance.0].source;
            return if self.same_block(known, source) {
                Ok(instance)
            } else {
                Err(Wrong::malformed())
            };
        }
        let instance = Instance(self.region.instances.push(InstanceNode {
            source,
            under: Some((at, site)),
        }));
        self.region.instance_keys.insert(key, instance);
        Ok(instance)
    }

    fn path_of(
        &self,
        work: &TermBuilder<'s>,
        instance: Instance,
        site: Site,
    ) -> Option<(Site, Site)> {
        match self.block(instance) {
            None => work.of_site(site).path,
            Some(block) => block.of_site(site).path,
        }
    }

    /// The instance the mention at a site of the block of an instance
    /// reads, the site being a path or not.
    fn instance_at(
        &mut self,
        work: &TermBuilder<'s>,
        at: Instance,
        site: Site,
    ) -> Result<Instance, Wrong> {
        let (under, inner) = match self.path_of(work, at, site) {
            Some((parent, inner)) => (
                self.nested(|state| state.instance_at(work, at, parent))?,
                inner,
            ),
            None => (at, site),
        };
        let import = match self.block(under) {
            None => work.of_site(inner).mentioned,
            Some(block) => block.of_site(inner).mentioned,
        };
        let import = import.ok_or(Wrong::malformed())?;
        let global = self.resolve(work, under, luminus_terms::Target::Imported(import));
        self.instance_under(under, Some(inner), global.source)
    }

    /// The reading of the block of a member mentioned at a site of an
    /// instance: the instance itself for a member of its own block, which
    /// stands at the block's levels, and the reading under the mention
    /// otherwise. A site that is a path names the reading it is the path
    /// of.
    pub(crate) fn instance_of(
        &mut self,
        work: &TermBuilder<'s>,
        global: Global,
        at: Instance,
        site: Option<Site>,
    ) -> Result<Instance, Wrong> {
        if self.same_block(global.source, self.region.instances[at.0].source) {
            return Ok(at);
        }
        let Some(site) = site else {
            return self.instance_under(at, None, global.source);
        };
        match self.path_of(work, at, site) {
            Some((parent, inner)) => {
                let under = self.instance_at(work, at, parent)?;
                self.instance_under(under, Some(inner), global.source)
            }
            None => self.instance_under(at, Some(site), global.source),
        }
    }

    /// The level of the sort a site of the block of an instance writes.
    fn level(
        &mut self,
        work: &TermBuilder<'s>,
        instance: Instance,
        site: Site,
    ) -> Result<Level, Wrong> {
        let (instance, site) = match self.path_of(work, instance, site) {
            Some((parent, inner)) => (self.instance_at(work, instance, parent)?, inner),
            None => (instance, site),
        };
        if let Some(level) = self.region.level_keys.get((instance, site)) {
            return Ok(level);
        }
        let level = Level(self.region.levels.push(LevelNode { instance, site }));
        self.region.level_keys.insert((instance, site), level);
        Ok(level)
    }

    /// The level a sort stands at. A sort its block defines as a `max`
    /// is read as that `max` where a rule compares it (`defined_parts`),
    /// and not before.
    #[inline]
    pub fn sort_level(
        &mut self,
        work: &TermBuilder<'s>,
        instance: Instance,
        site: Site,
    ) -> Result<Found, Wrong> {
        Ok(Found::one(self.level(work, instance, site)?))
    }

    /// The parts of the `max` a level is defined as in its block, read
    /// under the instance of the level; none for a level that is defined
    /// as nothing. A part may be defined in its turn, in the block it is
    /// read in.
    pub fn defined_parts(
        &mut self,
        work: &TermBuilder<'s>,
        level: Level,
    ) -> Result<Option<Parts>, Wrong> {
        let LevelNode { instance, site } = self.region.levels[level.0];
        let atoms = match self.block(instance) {
            None => work.defined(site).map(<[Atom]>::to_vec),
            Some(block) => block.defined(site).map(<[Atom]>::to_vec),
        };
        let Some(atoms) = atoms else {
            return Ok(None);
        };
        let mut parts = Vec::with_capacity(atoms.len());
        for atom in atoms {
            let part = match atom.level {
                None => None,
                Some(site) => Some(self.level(work, instance, site)?),
            };
            // A level defined as itself would never be read to its end.
            if part == Some(level) {
                return Err(Wrong::malformed());
            }
            parts.push((part, atom.steps));
        }
        Ok(Some(parts))
    }

    /// The sites from the block in work down to an instance; none where a
    /// mention on the way writes no site.
    #[inline]
    pub fn instance_sites(&self, mut instance: Instance) -> Option<Vec<Site>> {
        let mut sites = Vec::new();
        while let Some((under, site)) = self.region.instances[instance.0].under {
            sites.push(site?);
            instance = under;
        }
        sites.reverse();
        Some(sites)
    }

    #[inline]
    pub fn level_sites(&self, level: Level) -> Option<Vec<Site>> {
        let node = self.region.levels[level.0];
        let mut sites = self.instance_sites(node.instance)?;
        sites.push(node.site);
        Some(sites)
    }

    /// Whether the block of a member has a level a mention could read.
    #[inline]
    pub fn has_levels(&self, global: Global) -> bool {
        self.block_of(global).is_none_or(|block| block.has_levels())
    }
}

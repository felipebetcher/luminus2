//! The rules only a run that writes its block runs: a value written back
//! where a node states it, a hole, and a part bound in front of the
//! statement in work. `Kernel::admit`'s run does not write, so it reaches
//! none of these, by type (`Writes`).
//!
//! Time: each is O(1) beside the quote of the value it writes back.

use crate::rules::action::Leaned;
use std::sync::Arc;

use luminus_terms::{Block, Bound, Member, Target as Import, Term, Unknown};

use crate::rules::action::Verdict;
use crate::rules::check::Check;
use crate::rules::run::{Refusal, Run, Wrong};
use crate::rules::typed::{Expected, Typed, Writing as _};
use crate::rules::typing::Sequence;
use crate::rules::value::{Environment, Value};
use crate::writer::builder::Writer;
use crate::writer::quote::{
    Escape, Renaming, Target, quote, quote_closed, quote_naming, quote_renamed, quote_within,
};

/// A constructor of a `type` at its arguments: the types of its fields
/// asked, and its value where every field was given.
pub struct ConstructorAt {
    pub fields: Vec<Value<Unknown>>,
    pub value: Option<Value<Unknown>>,
}

/// A run that writes the block in work: an elaborator's. What a value
/// written back as a term reads of the scope (`quote.rs`), and what it is
/// told of what the writer made. `Kernel::admit`'s run is none, so it has
/// no quote and no unknown, by type.
pub trait Writes<'s>: Run<'s, Unknown = Unknown, Writing = Writer> {
    /// The environment an unknown's scope reads.
    fn home(&self, unknown: Unknown) -> Environment;

    /// Whether the scope of `inner` is that of `outer` or goes on from it.
    fn within(&self, outer: Unknown, inner: Unknown) -> bool;

    /// Whether the scope of an unknown is the scope now, or one it goes
    /// on from.
    fn open(&self, unknown: Unknown) -> bool;

    /// Told of an unknown the writer made in the scope of another, of a
    /// type.
    fn made_beside(&mut self, unknown: Unknown, other: Unknown, type_: Value<Unknown>);

    /// Told that an unknown was solved in the writer: what waits on it
    /// wakes.
    fn now_solved(&mut self, unknown: Unknown);

    /// Told of an unknown the writer made in the scope now, of a type,
    /// which the end of its statement must see filled.
    fn made_here(&mut self, unknown: Unknown, type_: Value<Unknown>);

    /// Told that an unknown, whose value is `written`, stands for a value
    /// that cannot be written yet: the two are to be one.
    ///
    /// # Errors
    ///
    /// What comparing the two refuses.
    fn stands_for(
        check: &mut Check<'s, Self>,
        written: Value<Unknown>,
        value: Value<Unknown>,
    ) -> Result<(), Refusal<Unknown>>;

    /// The slot of the imports that names a member of another block.
    fn import(&mut self, block: &'s Arc<Block>, member: Member) -> Import;

    /// What the check and whoever runs the rules did from here on, to
    /// keep or to give up as one: writing a value back may solve
    /// unknowns on the way and then find it cannot be written.
    type Trial;

    fn attempt(check: &mut Check<'s, Self>) -> Self::Trial;

    fn keep(check: &mut Check<'s, Self>, trial: Self::Trial);

    fn give_up(check: &mut Check<'s, Self>, trial: Self::Trial);
}

impl<'s, R: Writes<'s>> Check<'s, R> {
    /// A term a rule of the writer wrote at the scope now, at the type
    /// the rule gives it: an unknown, a value written back.
    pub(crate) fn written_here(&mut self, term: Term, type_: Value<Unknown>) -> Typed<Unknown> {
        let environment = self.run.writing().environment_now();
        self.part_now(term, type_, environment)
    }

    /// A new unknown of the scope of another, of a type. O(1).
    pub(crate) fn unknown_beside(&mut self, other: Unknown, type_: Value<Unknown>) -> Unknown {
        let builder = &mut self.run.writing().builder;
        let depth = builder.unknown_depth(other);
        let detached = builder.detach(depth);
        let (unknown, _) = builder.unknown();
        builder.attach(detached);
        self.run.made_beside(unknown, other, type_);
        unknown
    }

    /// The rule of a solution: an unknown is the value a comparison found
    /// it equals, written in the unknown's scope, through `renaming`
    /// where the unknown is read in another environment than its own.
    /// A function and a tuple are written as the name of a sequence that
    /// binds them with the type of the unknown (`bound_with_type`). What
    /// writing did on the way is given up where the value cannot be
    /// written, and the answer then says why. That the value has the
    /// type of the unknown is what the comparison found; the kernel's
    /// walk of the frozen block checks the term.
    ///
    /// # Errors
    ///
    /// What writing the value back refuses.
    pub fn solve_to(
        &mut self,
        unknown: Unknown,
        value: Value<Unknown>,
        renaming: Option<Renaming>,
    ) -> Result<Result<(), Escape>, Wrong> {
        self.solve_written(unknown, |check| match renaming {
            Some(renaming) => quote_renamed(check, value, unknown, renaming),
            None => quote(check, value, Target::ScopeOf(unknown)),
        })
    }

    /// The rule of a solution of an unknown applied to distinct variables
    /// out of its scope: it is the function of them whose body is the
    /// value the comparison found (`quote_over_spine`), at its type, a
    /// function type of as many binders.
    ///
    /// # Errors
    ///
    /// What writing the value back refuses.
    pub fn solve_to_spine(
        &mut self,
        unknown: Unknown,
        type_: Value<Unknown>,
        spine: &[crate::rules::value::Local<Unknown>],
        value: Value<Unknown>,
    ) -> Result<Result<(), Escape>, Wrong> {
        self.solve_written(unknown, |check| {
            crate::writer::quote::quote_over_spine(check, value, unknown, type_, spine)
        })
    }

    /// Solves an unknown to the term `write` writes in its scope, what
    /// writing did given up where it cannot be written.
    fn solve_written(
        &mut self,
        unknown: Unknown,
        write: impl FnOnce(&mut Self) -> Result<Term, Escape>,
    ) -> Result<Result<(), Escape>, Wrong> {
        let trial = R::attempt(self);
        let mentions = self.recursion.own_written;
        let written = write(self);
        match written {
            Ok(term) => {
                R::keep(self, trial);
                let term = self.with_its_type(unknown, term);
                // No rule walked the solution where the unknown stands:
                // what it mentions of the block in work is logged as the
                // kernel's driver logs it there.
                if self.recursion.own_written != mentions {
                    let home = self.run.home(unknown);
                    self.written_read(term, home)?;
                }
                self.solve_unknown(unknown, term);
                Ok(Ok(()))
            }
            Err(Escape::Wrong(wrong)) => {
                R::give_up(self, trial);
                Err(wrong)
            }
            Err(escape) => {
                R::give_up(self, trial);
                Ok(Err(escape))
            }
        }
    }

    /// The decided term closed over the locals it reads
    /// (`language/proofs.md`, The `decided` term), written where the
    /// builder stands in the scope of the unknown under the binders of
    /// `outer`: a function of them, applied to them. The function is
    /// bound by a statement under its type, which only a rule can type:
    /// `{ proof: function (l: L, ..) -> G = function (l, ..) { decided };
    /// proof(l, ..) }`. Each local is a binder of its type, written over
    /// those before it, and the goal and the hypotheses are written over
    /// all. A local with a value is no binder: it is written where it is
    /// mentioned as its value under its type (`quote_closed`), so the
    /// function and its type mention nothing of the scope and read as the
    /// site does. With no local it is the decided term alone. A local the
    /// term is applied to whose value is an unknown not solved yet is a
    /// name reserved in front of a statement still walked, as the one that
    /// binds this very hole: the term would be read through itself
    /// (`Escape::Occurs`). O(the locals and the terms written).
    pub(crate) fn closed_decided(
        &mut self,
        unknown: Unknown,
        decided: &crate::writer::proof::DecidedPart,
        outer: &[(crate::rules::value::Local<Unknown>, u32)],
    ) -> Result<Term, Escape> {
        let crate::writer::proof::DecidedPart {
            goal,
            hypotheses,
            types: stated,
            certificate,
            closed_over: locals,
        } = decided;
        let (goal, certificate) = (*goal, certificate.as_slice());
        for local in locals {
            if let Some(value) = self.local_value(*local) {
                let value = self.state.force(&self.run, value)?;
                if self.state.flexible(value).is_some() {
                    return Err(Escape::Occurs);
                }
            }
        }
        let mut naming = Vec::with_capacity(locals.len());
        let mut types = Vec::with_capacity(locals.len());
        let mut opened = Vec::with_capacity(locals.len());
        for local in locals {
            let type_ = self.state.region.locals[local.0].type_;
            types.push(quote_closed(self, type_, &naming)?);
            opened.push(self.run.writing().builder.bind());
            let level = self.run.writing().builder.depth() - 1;
            naming.push((*local, level));
        }
        let count = hypotheses.len();
        let mut parts = Vec::with_capacity(2 * count + 1);
        for value in std::iter::once(&goal).chain(hypotheses).chain(stated) {
            parts.push(quote_closed(self, *value, &naming)?);
        }
        let (goal, hypotheses, stated) = (parts[0], &parts[1..=count], &parts[1 + count..]);
        if locals.is_empty() {
            let builder = &mut self.run.writing().builder;
            return Ok(builder.decided(goal, hypotheses, stated, certificate));
        }
        let binder = |type_| luminus_terms::Binder {
            type_,
            name: None,
            mark: None,
            constant: false,
            default: luminus_terms::Default::Written,
        };
        let builder = &mut self.run.writing().builder;
        let binders: Vec<_> = opened
            .iter()
            .zip(&types)
            .map(|(at, type_)| (*at, binder(*type_)))
            .collect();
        let function_type = builder.function_type(luminus_terms::Kind::Erased, &binders, goal);
        // The same binders again, at the same levels, for the function.
        let opened: Vec<_> = types.iter().map(|_| builder.bind()).collect();
        let binders: Vec<_> = opened
            .iter()
            .zip(&types)
            .map(|(at, type_)| (*at, binder(*type_)))
            .collect();
        let body = builder.decided(goal, hypotheses, stated, certificate);
        let function = builder.function(luminus_terms::Kind::Erased, &binders, body);
        let name = builder.bind();
        let mut arguments = Vec::with_capacity(locals.len());
        for local in locals {
            arguments.push(quote_within(self, Value::Local(*local), unknown, outer)?);
        }
        let builder = &mut self.run.writing().builder;
        let callee = builder.variable(name);
        let result = builder.application(callee, &arguments);
        let statement = Bound::Bind {
            type_: function_type,
            mark: None,
            constant: false,
            value: function,
        };
        Ok(builder.sequence(&[statement], &[(name, None)], result))
    }

    /// A term the kernel's driver only checks (`Check::inferable`) that
    /// solves an unknown, with the type of the unknown: written in its
    /// scope where the type can be, and as it is otherwise. O(the type)
    /// for such a term, and the results of its sequences otherwise.
    fn with_its_type(&mut self, unknown: Unknown, term: Term) -> Term {
        if self.inferable_term(term) {
            return term;
        }
        let Some(type_) = self.run.unknown_type(unknown) else {
            return term;
        };
        let trial = R::attempt(self);
        match quote(self, type_, Target::ScopeOf(unknown)) {
            Ok(type_term) => {
                R::keep(self, trial);
                self.bound_with_type(unknown, term, type_term)
            }
            Err(_) => {
                R::give_up(self, trial);
                term
            }
        }
    }

    /// Reads a term written back from a value as the kernel's driver
    /// reads it in the frozen block, where nothing is counted: no rule
    /// wrote it, and the mentions and the calls it holds of members of
    /// the block in work whose cycle is not whole are logged so
    /// (`termination.rs`), as the kernel logs them. O(the term).
    pub(crate) fn written_read(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Result<(), Wrong> {
        let read = self.read_back(term, environment);
        match read {
            Ok(_) | Err(Refusal::Stuck(_)) => Ok(()),
            Err(Refusal::Wrong(wrong)) => Err(wrong),
        }
    }

    /// Solves an unknown to a term of its scope, and wakes what waits on
    /// it.
    pub(crate) fn solve_unknown(&mut self, unknown: Unknown, solution: Term) {
        self.run.writing().builder.solve(unknown, solution);
        self.run.now_solved(unknown);
    }
}

impl<'s, R: Writes<'s>> Check<'s, R> {
    /// A new unknown of a type in the scope now, as a term and its value;
    /// whoever runs the rules says what fills it.
    pub(crate) fn unknown_here(&mut self, type_: Value<Unknown>) -> Result<(Unknown, Term), Wrong> {
        let (unknown, term) = self.run.writing().builder.unknown();
        self.run.made_here(unknown, type_);
        Ok((unknown, term))
    }

    /// The value of an unknown made in the scope now, read here: what a
    /// comparison that would solve it compares. O(1).
    ///
    /// # Errors
    ///
    /// None yet: reading an unknown refuses nothing.
    pub fn unknown_read_here(&mut self, unknown: Unknown) -> Result<Value<Unknown>, Wrong> {
        let term = self.run.writing().builder.unknown_mention(unknown);
        let environment = self.run.writing().environment_now();
        self.evaluate(term, environment)
    }

    /// A value a node states, written back in the scope now: the type of
    /// a statement, a motive, the type of a hypothesis. Where the value
    /// holds an unknown that is not written yet, an unknown stands for
    /// it, and is solved to the value once it can be written.
    ///
    /// # Errors
    ///
    /// What writing the value back refuses.
    #[doc(hidden)]
    pub fn stated_value(
        &mut self,
        value: Value<Unknown>,
        type_: Value<Unknown>,
        naming: &[(crate::rules::value::Local<Unknown>, u32)],
    ) -> Result<Term, Refusal<Unknown>> {
        match quote_naming(self, value, Target::Here, naming, &mut Vec::new()) {
            Ok(term) => Ok(term),
            Err(Escape::Waits(_)) => {
                let (_, term) = self.unknown_here(type_)?;
                let environment = self.run.writing().environment_now();
                let written = self.evaluate(term, environment)?;
                R::stands_for(self, written, value)?;
                Ok(term)
            }
            Err(Escape::Wrong(wrong)) => Err(wrong.into()),
            Err(Escape::OutOfScope | Escape::Occurs) => Err(Wrong::Malformed.into()),
        }
    }

    /// The rule of a hole: a new unknown of the scope now, a term of the
    /// type a rule asked of it, whose solution unification or the end of
    /// its statement gives. O(1).
    ///
    /// # Errors
    ///
    /// None yet: making an unknown refuses nothing.
    pub fn hole(
        &mut self,
        expected: Expected<Unknown>,
    ) -> Result<(Unknown, Typed<Unknown>), Refusal<Unknown>> {
        let (unknown, term) = self.unknown_here(expected.type_())?;
        Ok((unknown, self.written_here(term, expected.type_())))
    }

    /// A new unknown of a type, in the scope where the writer stands: a
    /// hole the checker fills itself. O(1).
    ///
    /// # Errors
    ///
    /// None yet: making an unknown refuses nothing.
    pub fn hole_of(
        &mut self,
        type_: Value<Unknown>,
    ) -> Result<(Unknown, Typed<Unknown>), Refusal<Unknown>> {
        self.hole(Expected(type_))
    }

    /// The rule of a hole where a type is asked: a new unknown that is
    /// some type. O(1).
    ///
    /// # Errors
    ///
    /// None yet: making an unknown refuses nothing.
    pub fn type_hole(&mut self) -> Result<(Unknown, Typed<Unknown>), Refusal<Unknown>> {
        let any = self.expected(Value::sort(None));
        self.hole(any)
    }

    /// A member of another block at values, as a proposer offers it for
    /// the solution of an unknown: the table of instances offers an
    /// instance so. Its levels are read at a site of its own where its
    /// block has levels, as at a mention. O(the values).
    ///
    /// # Errors
    ///
    /// What reading the member refuses.
    pub fn member_at(
        &mut self,
        target: Import,
        values: &[Value<Unknown>],
    ) -> Result<Value<Unknown>, Wrong> {
        let site = match target {
            Import::Own(_) => None,
            Import::Imported(import) => {
                let (block, _) = self.run.imported(import);
                match block.has_levels() {
                    // No term is written for the mention, so the block
                    // is told what its site mentions: a value read
                    // through it is written back by the path of the site.
                    true => {
                        let site = self.new_site()?;
                        self.run.writing().builder.mention_read_at(site, import);
                        Some(site)
                    }
                    false => None,
                }
            }
        };
        let root = self.state.root;
        let member = self.state.mention(&self.run, root, target, site)?;
        if values.is_empty() {
            return Ok(member);
        }
        let arguments = self.values(values);
        self.state.applied(&self.run, member, arguments)
    }

    /// A value applied to values, as evaluation applies it. O(the values)
    /// beside what the application computes.
    ///
    /// # Errors
    ///
    /// What applying it refuses.
    pub fn applied_to(
        &mut self,
        function: Value<Unknown>,
        values: &[Value<Unknown>],
    ) -> Result<Value<Unknown>, Wrong> {
        if values.is_empty() {
            return Ok(function);
        }
        let arguments = self.values(values);
        self.state.applied(&self.run, function, arguments)
    }

    /// The tuple of values. O(the values).
    pub fn tuple_value(&mut self, fields: &[Value<Unknown>]) -> Value<Unknown> {
        let fields = self.values(fields);
        self.state.region.tuple(fields)
    }

    /// The constructors of the `type` a value is of at its arguments, where
    /// it is one: for each, the type of each field, given the fields
    /// before it as `fields` says, and the value of the constructor at
    /// fields. `fields` has a value for each field of the constructor
    /// asked; a field it has none for yet is asked with `None`.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn constructor_fields(
        &mut self,
        of: Value<Unknown>,
        number: usize,
        fields: &[Value<Unknown>],
    ) -> Result<Option<ConstructorAt>, Wrong> {
        let Value::Rigid(rigid) = self.weak_head(of)? else {
            return Ok(None);
        };
        let former = self.state.region.rigids[rigid.0];
        let Some(constructor) = self
            .state
            .constructor_mention(&self.run, former.mention, number)
        else {
            return Ok(None);
        };
        let parameters = self.state.parameters(&self.run, former.global())?;
        let (Some(mut telescope), _) = self.fields_of(former, constructor)? else {
            // A constructor with no binder is its value.
            let given = former
                .arguments
                .unwrap_or(crate::rules::value::Arguments::NONE);
            let value = fields.is_empty().then(|| {
                self.state.region.rigid(crate::rules::value::RigidNode {
                    mention: constructor,
                    arguments: (given.count > 0).then_some(given),
                })
            });
            return Ok(Some(ConstructorAt {
                fields: Vec::new(),
                value,
            }));
        };
        let count = telescope.count() - parameters;
        let mut types = Vec::with_capacity(count as usize);
        for position in 0..count as usize {
            types.push(self.parameter(&telescope)?);
            match fields.get(position) {
                Some(field) => self.give(&mut telescope, *field)?,
                None => break,
            }
        }
        let value = if fields.len() == count as usize {
            let given = former
                .arguments
                .unwrap_or(crate::rules::value::Arguments::NONE);
            let mut arguments = Vec::with_capacity((parameters + count) as usize);
            for position in 0..parameters {
                arguments.push(
                    self.state
                        .region
                        .value(given.start + position)
                        .ok_or(Wrong::Malformed)?,
                );
            }
            arguments.extend_from_slice(fields);
            let arguments = self.state.run_of(&arguments);
            Some(
                self.state
                    .constructed(&self.run, rigid, number, arguments)?,
            )
        } else {
            None
        };
        Ok(Some(ConstructorAt {
            fields: types,
            value,
        }))
    }

    /// A member of another block applied to values, and its type there:
    /// the made hypotheses of a decided hole, a lemma at the arguments of
    /// what it states a fact of. O(the binders of its type).
    ///
    /// # Errors
    ///
    /// `ArgumentCount` where the values are not one for each binder.
    pub fn member_applied(
        &mut self,
        target: Import,
        values: &[Value<Unknown>],
    ) -> Result<(Value<Unknown>, Value<Unknown>), Wrong> {
        let site = match target {
            Import::Own(_) => None,
            Import::Imported(import) => {
                let (block, _) = self.run.imported(import);
                match block.has_levels() {
                    // No term is written for the mention, so the block
                    // is told what its site mentions: a value read
                    // through it is written back by the path of the site.
                    true => {
                        let site = self.new_site()?;
                        self.run.writing().builder.mention_read_at(site, import);
                        Some(site)
                    }
                    false => None,
                }
            }
        };
        let root = self.state.root;
        let member = self.state.mention(&self.run, root, target, site)?;
        // A made hypothesis stands where nothing runs.
        self.enter_erased();
        let type_ = self.mention_type(target, site);
        self.leave();
        let mut type_ = type_?;
        let value = if values.is_empty() {
            member
        } else {
            let Value::FunctionType(closure) = self.weak_head(type_)? else {
                return Err(Wrong::ArgumentCount);
            };
            let mut telescope = self.telescope_of(closure)?;
            for value in values {
                self.give(&mut telescope, *value)?;
            }
            type_ = self.result(&telescope)?;
            let arguments = self.values(values);
            self.state.applied(&self.run, member, arguments)?
        };
        Ok((value, type_))
    }

    /// A function applied to values, as a proposer offers it for the
    /// solution of an unknown: the fuel a call of a join point passes,
    /// `fuel.below(y, smaller)`. O(the values).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn value_applied(
        &mut self,
        function: Value<Unknown>,
        values: &[Value<Unknown>],
    ) -> Result<Value<Unknown>, Wrong> {
        let arguments = self.values(values);
        self.state.applied(&self.run, function, arguments)
    }

    /// Fills an unknown that stood for a part whose walk waited: the
    /// part, walked in the unknown's scope, is its solution. The type of
    /// the part is the driver's to compare with the unknown's.
    ///
    /// # Errors
    ///
    /// `Misplaced` where the part was not written in the unknown's scope.
    pub fn fill_unknown(
        &mut self,
        unknown: Unknown,
        part: Typed<Unknown>,
    ) -> Result<(), Refusal<Unknown>> {
        if part.depth() != self.run.writing().builder.unknown_depth(unknown) {
            return Err(Wrong::Misplaced.into());
        }
        let term = self.with_its_type(unknown, part.term());
        self.solve_unknown(unknown, term);
        Ok(())
    }

    /// A function or a tuple that solves an unknown, as the name of a
    /// sequence that binds it with the type of the unknown, written in
    /// the unknown's scope: an unknown stands wherever a term does, and a
    /// function and a tuple have no type of their own. The type is
    /// written by quote in that scope; where it cannot be, the term is
    /// as it was. O(the type) for a function or a tuple, and nothing
    /// otherwise.
    pub(crate) fn bound_with_type(
        &mut self,
        unknown: Unknown,
        term: Term,
        type_term: Term,
    ) -> Term {
        let builder = &mut self.run.writing().builder;
        let depth = builder.unknown_depth(unknown);
        let detached = builder.detach(depth);
        let variable = builder.bind();
        let name = builder.at(depth);
        let statement = Bound::Bind {
            type_: type_term,
            mark: None,
            constant: false,
            value: term,
        };
        let bound = builder.sequence(&[statement], &[(variable, None)], name);
        builder.attach(detached);
        bound
    }

    /// A value that is a type, written back and typed by the rules over
    /// the term written, where nothing is counted: what a node needs
    /// where a value is all a driver has, as the type of a binder a
    /// result names by its parameter. The
    /// term is the value written, by quote; its type is what the rules
    /// find of that term, so no type is told. O(the term written).
    ///
    /// # Errors
    ///
    /// What writing the value back refuses, and what the rules refuse of
    /// the term written.
    pub fn written_typed(
        &mut self,
        value: Value<Unknown>,
    ) -> Result<Typed<Unknown>, Refusal<Unknown>> {
        self.written_typed_naming(value, &[])
    }

    /// A type written back as `written_typed` does, where each local of
    /// `naming` is written as the binder at the level beside it: a
    /// binder opened since that stands for the local.
    ///
    /// # Errors
    ///
    /// What writing the type back refuses.
    pub fn written_typed_naming(
        &mut self,
        value: Value<Unknown>,
        naming: &[(crate::rules::value::Local<Unknown>, u32)],
    ) -> Result<Typed<Unknown>, Refusal<Unknown>> {
        let term = self.stated_value(value, Value::sort(None), naming)?;
        let environment = self.run.writing().environment_now();
        self.read_back(term, environment)
    }

    /// Reads a term written back by the kernel's driver, where nothing is
    /// counted. A function in it is no body in work: the function a join
    /// point or a member awaits as its body is held back while it is read
    /// (`termination.rs`, `hold_body`), so its binders are no parameters
    /// the calls of that body are read against. O(the term).
    fn read_back(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Result<Typed<Unknown>, Refusal<Unknown>> {
        let held = self.hold_body();
        self.enter_erased();
        let typed = self.infer(term, environment);
        self.leave();
        self.body_awaited_again(held);
        typed
    }

    /// The type of a sequence, which the other branches of a statement
    /// that takes a value apart give: the type expected of it, or, where
    /// none is, an unknown type it then has. The rule of a hole, for the
    /// type of a sequence.
    ///
    /// # Errors
    ///
    /// None yet: making an unknown refuses nothing.
    pub fn sequence_type(
        &mut self,
        sequence: &mut Sequence<Unknown>,
    ) -> Result<Expected<Unknown>, Refusal<Unknown>> {
        if let Some(expected) = sequence.expected() {
            return Ok(expected);
        }
        let (_, term) = self.unknown_here(Value::sort(None))?;
        let environment = self.run.writing().environment_now();
        let type_ = self.evaluate(term, environment)?;
        let expected = self.expected(type_);
        sequence.set_expected(expected);
        Ok(expected)
    }

    /// A value written back as the part a rule asked for at a type: a
    /// parameter a constructor takes from the type expected, a side of a
    /// cast. The term is the value written, by quote; that the value has
    /// the type is what the kernel's walk of the block checks. This is
    /// the one door of the typed terms.
    ///
    /// # Errors
    ///
    /// What writing the value back refuses.
    pub fn written_back(
        &mut self,
        value: Value<Unknown>,
        expected: Expected<Unknown>,
    ) -> Result<Typed<Unknown>, Refusal<Unknown>> {
        let mentions = self.recursion.own_written;
        let term = self.stated_value(value, expected.type_(), &[])?;
        // Where nothing is counted, the kernel's driver reads the part
        // there, and logs what it mentions of the block in work; so does
        // this, as no rule walked it. Where code runs, the value is one a
        // rule walked where it stood.
        if self.recursion.own_written != mentions && self.count.erased > 0 {
            let environment = self.run.writing().environment_now();
            self.written_read(term, environment)?;
        }
        let typed = self.written_here(term, expected.type_());
        // The term is the value written: the rule that takes it reads the
        // value it was written from, which a comparison then meets as it
        // stands elsewhere, and not one evaluated again from the term.
        typed.value.set(Some((value, self.state.region.dropped)));
        Ok(typed)
    }

    /// The rule of a part bound in front of the statement in work: a
    /// statement of the sequence that binds a name, unnamed in the
    /// source, to the part, of the type the rule found for it, which the
    /// statement states. The answer is the binding; the name's binder is
    /// open in the writer, and the scope stands inside it. A `constant`
    /// is a part the checker computed (`Check::computed`). `began` is
    /// where the walk of the part began: the name is closed where what
    /// was walked since is, as the kernel reads the statement.
    ///
    /// # Errors
    ///
    /// `Misplaced`, `Malformed` where the sequence has no name left, and
    /// what writing the type back refuses.
    pub fn bind_in_front(
        &mut self,
        sequence: &mut Sequence<Unknown>,
        (mut part, began): (Typed<Unknown>, &crate::rules::count::Began),
        verdict: Verdict,
        members: &[Leaned<Unknown>],
        name: Option<&str>,
        constant: bool,
    ) -> Result<Value<Unknown>, Refusal<Unknown>> {
        // The name stands where the part did, once, in its statement:
        // what the part holds, whole, is the name's.
        let holding = part.holding_taken();
        self.take(&part)?;
        let type_ = part.type_();
        let stated = self.stated_value(type_, Value::sort(None), &[])?;
        let value = self.value(&part)?;
        self.room(sequence, 1);
        let binding = self.name_value(
            sequence.names_mut(),
            (None, constant, began.entry()),
            type_,
            value,
            verdict,
            members,
        )?;
        self.local_holds(binding, holding);
        let at = sequence.next_at();
        let stated = self.statement_written(at, stated, Value::sort(None))?;
        let value = self.statement_part(at, 0, &part)?;
        sequence.push_written(Bound::Bind {
            type_: stated,
            mark: None,
            constant,
            value,
        });
        let name = name.map(|name| self.run.writing().builder.name(name));
        self.named_in(sequence, name);
        Ok(binding)
    }

    /// The rule of a statement reserved in front of the statement in
    /// work: a statement that binds a name, unnamed in the source, whose
    /// value is `part`, an unknown of the scope where the statement
    /// stands, which a part walked later solves (`Check::fill_unknown`).
    /// The name is bound now, so the statements after it are written over
    /// it, and its value is a second unknown of the scope inside it:
    /// whether the name is a binding of the part or a new value is decided
    /// when the part is walked (`settle_reserved`), and nothing can have
    /// opened the value of an unknown that has none. `began` is where the
    /// part's events stand. The answer is the name, whose binder is open
    /// in the writer, and the reservation. O(1) beside the type written.
    ///
    /// # Errors
    ///
    /// `Misplaced` where the unknown is not of the scope of the statement,
    /// and what writing the type back refuses.
    pub fn reserve(
        &mut self,
        sequence: &mut Sequence<Unknown>,
        part: &Typed<Unknown>,
        began: &crate::rules::count::Began,
        name: Option<&str>,
    ) -> Result<(Value<Unknown>, Reserved), Refusal<Unknown>> {
        let type_ = part.type_();
        let stated = self.stated_value(type_, Value::sort(None), &[])?;
        self.room(sequence, 1);
        let binding = self.state.region.local(type_);
        self.give_value(sequence.names_mut(), binding)?;
        self.bound_to(binding, None, began.entry());
        let Value::Local(local) = binding else {
            return Err(Wrong::Malformed.into());
        };
        let at = sequence.next_at();
        let stated = self.statement_written(at, stated, Value::sort(None))?;
        let value = self.statement_part(at, 0, part)?;
        sequence.push_written(Bound::Bind {
            type_: stated,
            mark: None,
            constant: false,
            value,
        });
        let name = name.map(|name| self.run.writing().builder.name(name));
        self.named_in(sequence, name);
        // The value of the name, until the part decides what it is.
        let (value, term) = self.unknown_here(type_)?;
        let environment = self.run.writing().environment_now();
        let read = self.evaluate(term, environment)?;
        self.state.region.locals[local.0].value = Some(read);
        // A function whose body holds the statement leans on it until it
        // is settled: a call through the function asks then whether the
        // part gave a new value (`Run::decided`).
        self.count.leans.push(Leaned::Reserved(value));
        Ok((
            binding,
            Reserved {
                part: part.term(),
                value,
                local,
                stays: std::marker::PhantomData,
            },
        ))
    }

    /// Decides what the name of a statement reserved in front is, once
    /// its part was walked, by the verdict of what was typed in it: a
    /// binding of the part, a new value, or a binding that leans on
    /// `members`, not decided yet. O(1).
    ///
    /// # Errors
    ///
    /// `Misplaced` where the part is of another scope than the statement.
    pub fn settle_reserved(
        &mut self,
        reserved: Reserved,
        verdict: Verdict,
        members: &[Leaned<Unknown>],
    ) -> Result<(), Wrong> {
        let local = reserved.local;
        let depth = self.run.writing().builder.unknown_depth(reserved.value);
        let detached = self.run.writing().builder.detach(depth);
        let term = match verdict {
            // A new value: nothing read the value of the name, which had
            // none, and the value of the name is the name itself.
            Verdict::NoTerm => {
                self.state.region.locals[local.0].value = None;
                Some(self.run.writing().builder.at(depth - 1))
            }
            Verdict::Term | Verdict::Undecided => {
                let (term, made) = self.run.writing().raise(reserved.part, depth - 1);
                if let Some(made) = made {
                    let type_ = self.state.region.locals[local.0].type_;
                    self.run.made(made, type_);
                }
                Some(term)
            }
        };
        self.run.writing().builder.attach(detached);
        let term = term.ok_or(Wrong::Misplaced)?;
        if verdict == Verdict::Undecided {
            let kept = &mut self.state.region.provisional;
            let start = kept.len() as u32;
            kept.extend_from_slice(members);
            let end = kept.len() as u32;
            self.state.region.locals[local.0].provisional = Some((start, end));
        }
        self.solve_unknown(reserved.value, term);
        Ok(())
    }
}

impl<'s, R: Writes<'s>> Check<'s, R> {
    /// A binding whose value is a call that is a term only where some
    /// members not decided yet are no actions (`Verdict::Undecided`): its
    /// value is set aside, and the name's value is an unknown of the scope
    /// inside it until the end of the block decides those members
    /// (`settle_late`). So no rule opens the value meanwhile: a rule that
    /// needs it waits on the unknown, as on any. None for a binding that
    /// leans on nothing. O(the value written back).
    ///
    /// # Errors
    ///
    /// What writing the value back refuses.
    pub fn decide_late(
        &mut self,
        binding: Value<Unknown>,
    ) -> Result<Option<Late>, Refusal<Unknown>> {
        let Value::Local(local) = binding else {
            return Ok(None);
        };
        let node = self.state.region.locals[local.0];
        let (Some(value), Some((start, end))) = (node.value, node.provisional) else {
            return Ok(None);
        };
        let members = self.state.region.provisional[start as usize..end as usize].to_vec();
        // The value as a term, and the name, of the scope inside it, where
        // the unknown stands.
        let term = self.stated_value(value, node.type_, &[])?;
        let builder = &mut self.run.writing().builder;
        let name = builder.at(builder.depth() - 1);
        let (unknown, mention) = self.unknown_here(node.type_)?;
        let environment = self.run.writing().environment_now();
        let read = self.evaluate(mention, environment)?;
        let node = &mut self.state.region.locals[local.0];
        node.value = Some(read);
        node.provisional = None;
        Ok(Some(Late {
            local,
            members,
            value: term,
            name,
            unknown,
        }))
    }

    /// Decides a binding set aside by `decide_late`, once the members it
    /// leans on are: the call it binds gives a new value where one of
    /// them is an action, and the name has no value; otherwise its value
    /// is the call. Solving the unknown wakes what waited on it. O(1).
    pub fn settle_late(&mut self, late: Late, acts: impl Fn(Leaned<Unknown>) -> bool) {
        let term = match late.members.iter().any(|leaned| acts(*leaned)) {
            true => {
                self.state.region.locals[late.local.0].value = None;
                late.name
            }
            false => late.value,
        };
        self.solve_unknown(late.unknown, term);
    }
}

/// A binding set aside until the end of its block (`Check::decide_late`):
/// its name, the members its call leans on, its value written back and the
/// name itself, each a term of the scope of the unknown that stands for
/// the name's value.
#[derive(Debug)]
#[must_use]
pub struct Late {
    local: crate::rules::value::Local<Unknown>,
    members: Vec<Leaned<Unknown>>,
    value: Term,
    name: Term,
    unknown: Unknown,
}

impl Late {
    /// The unknown that stands for the value of the name.
    #[must_use]
    pub fn unknown(&self) -> Unknown {
        self.unknown
    }
}

/// A statement reserved in front of the statement in work
/// (`Check::reserve`): its name, the unknown that stands for its part,
/// and the one that stands for the value of its name. It is not `Send`,
/// so a rule's closure does not carry it out of the walk it was made in.
#[derive(Debug)]
#[must_use]
pub struct Reserved {
    part: Term,
    value: Unknown,
    local: crate::rules::value::Local<Unknown>,
    stays: std::marker::PhantomData<*const ()>,
}

impl Reserved {
    /// The unknown that stands for the value of the name, by which a
    /// verdict that leans on the statement names it (`Leaned::Reserved`).
    #[must_use]
    pub fn unknown(&self) -> Unknown {
        self.value
    }

    /// The name the statement binds.
    #[must_use]
    pub fn local(&self) -> crate::rules::value::Local<Unknown> {
        self.local
    }
}

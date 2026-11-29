//! The rules that write a term beside the node of a rule: a value written
//! back where a node states it, a hole, and a part bound in front of the
//! statement in work.
//!
//! Time: each is O(1) beside the quote of the value it writes back.

use crate::rules::action::Leaned;

use luminus_terms::{Bound, Target as Import, Term, Unknown};

use crate::rules::action::Verdict;
use crate::rules::check::Check;
use crate::rules::entries::ReadAs;
use crate::rules::entries::Showing;
use crate::rules::run::{Conversion, Refusal, Wrong};
use crate::rules::termination::AwaitedSignature;
use crate::rules::typed::{Expected, Typed};
use crate::rules::typing::Sequence;
use crate::rules::undecided::Fitted;
use crate::rules::value::{Environment, Value};
use crate::writer::quote::{
    ClosedBinder, Escape, Renaming, Target, quote, quote_closed, quote_naming, quote_over_locals,
    quote_renamed, quote_within,
};

/// A constructor of a `type` at its arguments: the types of its fields
/// asked, and its value where every field was given.
pub struct ConstructorAt {
    pub fields: Vec<Value>,
    pub value: Option<Value>,
}

impl<'s> Check<'s> {
    /// A term a rule of the writer wrote at the scope now, at the type
    /// the rule gives it: an unknown, a value written back.
    pub(crate) fn written_here(&mut self, term: Term, type_: Value) -> Typed {
        let environment = self.work.environment_now();
        self.part_now(term, type_, environment)
    }

    /// A new unknown of the scope of another, of a type. O(1).
    pub(crate) fn unknown_beside(
        &mut self,
        other: Unknown,
        type_: Value,
    ) -> Result<Unknown, Wrong> {
        let builder = &mut self.work.builder;
        let depth = builder.unknown_depth(other);
        let detached = builder.detach(depth);
        let (unknown, _) = builder.unknown();
        builder.attach(detached);
        // It stands in the other's scope, under the other's refinement.
        let environment = self.entry_environment(other).unwrap_or(Environment::EMPTY);
        let refined = self.entries.refinement(other).flatten();
        self.entry_made(unknown, type_, (environment, refined))?;
        self.made_as(unknown, crate::rules::entries::MadeAs::Beside(other));
        Ok(unknown)
    }

    /// The rule of a solution: an unknown is the value a comparison found
    /// it equals, written in the unknown's scope, through `renaming`
    /// where the unknown is read in another environment than its own.
    /// A function and a tuple are written as the name of a sequence that
    /// binds them with the type of the unknown (`bound_with_type`). What
    /// writing did on the way is given up where the value cannot be
    /// written, and the answer then says why. Conversion is untyped, so
    /// nothing shows that the value has the type of the unknown: the
    /// term is checked against it (`Check::give_entry`), and where that
    /// check waits on another unknown nothing is given and the answer
    /// says what it waits on.
    ///
    /// # Errors
    ///
    /// What writing the value back refuses.
    pub fn solve_to(
        &mut self,
        unknown: Unknown,
        value: Value,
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
        type_: Value,
        spine: &[crate::rules::value::Local],
        value: Value,
        restricts: crate::writer::quote::Restricts,
    ) -> Result<Result<(), Escape>, Wrong> {
        self.solve_written(unknown, |check| {
            crate::writer::quote::quote_over_spine(check, value, unknown, type_, spine, restricts)
        })
    }

    /// Solves an unknown to the term `write` writes in its scope, what
    /// writing did given up where it cannot be written, or where the
    /// check of the term against the unknown's type waits: the entry is
    /// then given nothing, and the answer says what the check waits on.
    fn solve_written(
        &mut self,
        unknown: Unknown,
        write: impl FnOnce(&mut Self) -> Result<Term, Escape>,
    ) -> Result<Result<(), Escape>, Wrong> {
        let trial = self.checkpoint();
        let mentions = self.recursion.own_written;
        let given = write(self).and_then(|term| self.give_written(unknown, term, mentions));
        match given {
            Ok(()) => {
                self.commit(trial);
                Ok(Ok(()))
            }
            Err(Escape::Wrong(wrong)) => {
                self.rollback(trial);
                Err(wrong)
            }
            Err(escape) => {
                self.rollback(trial);
                Ok(Err(escape))
            }
        }
    }

    /// Gives an unknown a term written back in its scope: bound with the
    /// unknown's type where the driver of a finished term only checks it, what it
    /// mentions of the block in work logged, and given through the check
    /// of its type (`Check::give_entry`). `mentions` is how many
    /// mentions of the block in work quote had written before it.
    fn give_written(&mut self, unknown: Unknown, term: Term, mentions: u64) -> Result<(), Escape> {
        let term = self.with_its_type(unknown, term);
        // No rule walked the solution where the unknown stands: what it
        // mentions of the block in work is logged as the driver of a finished term
        // logs it there.
        if self.recursion.own_written != mentions {
            let home = self.entry_environment(unknown).ok_or(Wrong::Malformed)?;
            self.written_read(term, home)?;
        }
        Ok(self.give_entry(unknown, term, Showing::nothing())?)
    }

    /// The decided term (`language/proofs.md`, The `decided` term),
    /// written where the builder stands in the scope of the unknown under
    /// the binders of `outer`: closed, applied to what it reads. Its goal
    /// is the function type of a binder for each local it reads, each of
    /// its type over those before it, then a binder for each hypothesis at
    /// the type the reading read it at, to what it proves:
    /// `decided(function (l: L, .., h: H, ..) -> G)(l, .., h, ..)`. A
    /// local with a value is no binder: it is written where it is
    /// mentioned as its value under its type (`quote_closed`), so the goal
    /// mentions nothing of the scope and reads as the site does. The
    /// locals and the hypotheses it is applied to are written at the site.
    /// A local the term is applied to whose value is an unknown not solved
    /// yet is a name reserved in front of a statement still walked, as the
    /// one that binds this very hole: the term would be read through
    /// itself (`Escape::Occurs`). O(the locals and the terms written).
    pub(crate) fn closed_decided(
        &mut self,
        unknown: Unknown,
        decided: &crate::writer::proof::DecidedPart,
        outer: &[(crate::rules::value::Local, luminus_terms::BinderLevel)],
    ) -> Result<Term, Escape> {
        let crate::writer::proof::DecidedPart {
            goal,
            hypotheses,
            types: stated,
            certificate,
            closed_over: locals,
        } = decided;
        for local in locals {
            if let Some(value) = self.local_value(*local) {
                let value = self.state.force(&self.work, value)?;
                if self.state.flexible(value).is_some() {
                    return Err(Escape::Occurs);
                }
            }
        }
        // The function type is erased, and nothing in it counts what it
        // closes over: each binder is held `ghost`, so a token in scope is
        // no value used once it takes (`language/theory.md`, Where marks
        // are written).
        let binder = |type_| luminus_terms::Binder {
            type_,
            name: None,
            mark: Some(luminus_terms::Class::Ghost),
            constant: false,
            default: luminus_terms::Default::Written,
        };
        let mut naming = Vec::with_capacity(locals.len());
        let mut binders = Vec::with_capacity(locals.len() + stated.len());
        for local in locals {
            let type_ = self.state.region()[*local].type_();
            let type_ = quote_closed(self, type_, &naming)?;
            let at = self.work.builder.bind();
            binders.push((at, binder(type_)));
            let level = at.level();
            naming.push((*local, level));
            // A branch of a proof by cases is written under its fields
            // probed again, each the variable of the search's field at
            // one place of `outer`: the term reads either as the binder.
            if let Some(&(_, place)) = outer.iter().find(|(named, _)| named == local) {
                for &(alias, at) in outer {
                    if at == place && alias != *local {
                        naming.push((alias, level));
                    }
                }
            }
        }
        for type_ in stated {
            let type_ = quote_closed(self, *type_, &naming)?;
            let at = self.work.builder.bind();
            binders.push((at, binder(type_)));
        }
        let proved = quote_closed(self, *goal, &naming)?;
        let builder = &mut self.work.builder;
        let closed = builder.function_type(luminus_terms::Kind::Erased, &binders, proved);
        let count = u32::try_from(locals.len()).map_err(|_| Escape::Wrong(Wrong::Malformed))?;
        let callee = builder.decided(closed, count, certificate);
        let mut arguments = Vec::with_capacity(binders.len());
        for value in locals
            .iter()
            .map(|local| Value::Local(*local))
            .chain(hypotheses.iter().copied())
        {
            arguments.push(quote_within(self, value, unknown, outer)?);
        }
        Ok(self.work.builder.application(callee, &arguments))
    }

    /// A term the driver of a finished term only checks (`Check::inferable`) that
    /// solves an unknown, with the type of the unknown: written in its
    /// scope where the type can be, and as it is otherwise. O(the type)
    /// for such a term, and the results of its sequences otherwise.
    fn with_its_type(&mut self, unknown: Unknown, term: Term) -> Term {
        if self.inferable_term(term) {
            return term;
        }
        let Some(type_) = self.entries.type_of(unknown) else {
            return term;
        };
        let trial = self.checkpoint();
        match quote(self, type_, Target::ScopeOf(unknown)) {
            Ok(type_term) => {
                self.commit(trial);
                self.bound_with_type(unknown, term, type_term)
            }
            Err(_) => {
                self.rollback(trial);
                term
            }
        }
    }

    /// Reads a term written back from a value by the driver of a finished
    /// term, where nothing is counted: no rule wrote it, and the mentions
    /// and the calls it holds of members of the block in work whose cycle
    /// is not whole are logged so (`termination.rs`), as a rule logs
    /// them. O(the term).
    pub(crate) fn written_read(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Result<(), Wrong> {
        let read = self.read_at(term, environment, ReadAs::Inferred);
        match read {
            Ok(_) | Err(Refusal::Stuck(_)) => Ok(()),
            Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => Err(wrong),
        }
    }
}

impl<'s> Check<'s> {
    /// A new unknown of a type in the scope now, as a term and its value;
    /// whoever runs the rules says what fills it.
    pub(crate) fn unknown_here(&mut self, type_: Value) -> Result<(Unknown, Term), Wrong> {
        let environment = self.work.environment_now();
        self.unknown_in(type_, environment)
    }

    /// A new unknown of a type where the writer stands, whose scope is
    /// `environment`: a value at each level the writer has a binder
    /// (`Check::entry_made`). O(1).
    fn unknown_in(
        &mut self,
        type_: Value,
        environment: Environment,
    ) -> Result<(Unknown, Term), Wrong> {
        let (unknown, term) = self.work.builder.unknown();
        let refined = self.refinement();
        self.entry_made(unknown, type_, (environment, refined))?;
        self.made_as(unknown, crate::rules::entries::MadeAs::Here);
        Ok((unknown, term))
    }

    /// The scope where the writer stands under binders a rule bound and
    /// whoever runs the rules has not entered yet (`naming`, each local
    /// with the level of its binder): the environment now, with each
    /// level from its depth to the writer's holding the local `naming`
    /// gives it. So an unknown made there holds the rule's locals in its
    /// scope, and a solution that names one is written over its binder.
    /// O(the binders named).
    ///
    /// # Errors
    ///
    /// `Malformed` where `naming` gives no local for such a level.
    pub(crate) fn environment_naming(
        &mut self,
        naming: &[(crate::rules::value::Local, luminus_terms::BinderLevel)],
    ) -> Result<Environment, Wrong> {
        let now = self.work.environment_now();
        let (outside, depth) = (self.state.region().depth(now), self.work.depth());
        let Some(count) = depth.binders_since(outside).filter(|count| *count > 0) else {
            return Ok(now);
        };
        let start = self.state.region_mut().reserve(count as usize).start();
        let opened = depth.binders().filter(|level| !outside.sees(*level));
        for (position, level) in opened.enumerate() {
            let &(local, _) = naming
                .iter()
                .find(|&&(_, at)| at == level)
                .ok_or(Wrong::Malformed)?;
            self.state
                .region_mut()
                .give(start + position as u32, Value::Local(local));
        }
        let frame = self.state.region_mut().frame_over(now, start);
        Ok(Environment::of(now, frame, count))
    }

    /// The value of an unknown made in the scope now, read here: what a
    /// comparison that would solve it compares. O(1).
    ///
    /// # Errors
    ///
    /// None yet: reading an unknown refuses nothing.
    pub fn unknown_read_here(&mut self, unknown: Unknown) -> Result<Value, Wrong> {
        let term = self.work.builder.unknown_mention(unknown);
        let environment = self.work.environment_now();
        self.evaluate(term, environment)
    }

    /// A value a node states, written back in the scope now: the type of
    /// a statement, a motive, the type of a hypothesis. Where the value
    /// holds an unknown that is not written yet, an entry stands for it,
    /// and the two are kept for the driver to make one once what the
    /// value waits on is given, owed (`Check::take_owed`).
    ///
    /// # Errors
    ///
    /// What writing the value back refuses.
    #[doc(hidden)]
    pub(crate) fn stated_value(
        &mut self,
        value: Value,
        type_: Value,
        naming: &[(crate::rules::value::Local, luminus_terms::BinderLevel)],
    ) -> Result<Term, Refusal> {
        match quote_naming(self, value, Target::Here, naming, &mut Vec::new()) {
            Ok(term) => Ok(term),
            Err(Escape::Waits(on)) => {
                // The entry stands where the writer does, under the
                // rule's binders, which its scope holds; its value is
                // read there, so the pair kept compares it with the value
                // stated over the same locals.
                let environment = self.environment_naming(naming)?;
                // A type that waits is of some sort, at a level of its
                // own: the type the entry is given raises it.
                let type_ = match type_ {
                    Value::Sort(None, level) if level == crate::rules::level::Found::LOWEST => {
                        self.some_sort()?
                    }
                    other => other,
                };
                let (entry, term) = self.unknown_in(type_, environment)?;
                let written = self.evaluate(term, environment)?;
                self.stated_waits_on(entry, written, value, on);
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
    pub fn hole(&mut self, expected: Expected) -> Result<(Unknown, Typed), Refusal> {
        let type_ = self.asked_at(expected)?;
        let (unknown, term) = self.unknown_here(type_)?;
        Ok((unknown, self.written_here(term, type_)))
    }

    /// The rule of the unknown that stands for a part whose walk waits
    /// on another: a hole where a type is asked, whose term holds what
    /// the part will hold once a walk taken up later gives it
    /// (`fill_unknown`), as the part would where it is taken
    /// (`holds.rs`, `Pending`). O(1).
    ///
    /// # Errors
    ///
    /// None yet: making an unknown refuses nothing.
    pub fn walk_waits(&mut self, expected: Expected) -> Result<(Unknown, Typed), Refusal> {
        let (unknown, typed) = self.hole(expected)?;
        self.recursion.walks_waiting.push(unknown);
        Ok((unknown, typed.standing_for_walk(unknown)))
    }

    /// A new unknown of a value that is a type, in the scope where the
    /// writer stands: a hole the checker fills itself. The value is asked
    /// to be a type (`as_type`), so a goal no rule typed is no hole.
    /// O(reading its type).
    ///
    /// # Errors
    ///
    /// `NotAType` where the value is no type.
    pub fn hole_of(&mut self, type_: Value) -> Result<(Unknown, Typed), Refusal> {
        let expected = self.as_type(type_)?;
        self.hole(expected)
    }

    /// The rule of a hole where a type is asked: a new unknown that is
    /// some type. O(1).
    ///
    /// # Errors
    ///
    /// None yet: making an unknown refuses nothing.
    pub fn type_hole(&mut self) -> Result<(Unknown, Typed), Refusal> {
        let any = self.some_sort()?;
        let any = self.expected(any);
        self.hole(any)
    }

    /// A sort at a level of its own, which no term writes: the sort of
    /// some type not known yet, which the type found raises. A level no
    /// term writes is eliminated where the block states its levels
    /// (`luminus_levels`, `recorded.rs`). O(1).
    fn some_sort(&mut self) -> Result<Value, Wrong> {
        let site = self.new_site()?;
        let root = self.state.root();
        let level = self.state.sort_level(&self.work, root, site)?;
        Ok(Value::Sort(None, level))
    }

    /// The site a mention of a member of another block is read at, where
    /// its block has levels: no term is written for the mention, so the
    /// block is told what its site mentions, and a value read through it
    /// is written back by the path of the site.
    pub(crate) fn member_site(
        &mut self,
        target: Import,
    ) -> Result<Option<luminus_terms::Site>, Wrong> {
        let Import::Imported(import) = target else {
            return Ok(None);
        };
        let (block, _) = luminus_terms::Imports::imported(&self.work, import);
        if !block.has_levels() {
            return Ok(None);
        }
        let site = self.new_site()?;
        self.work.builder.mention_read_at(site, import);
        Ok(Some(site))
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
        of: Value,
        number: usize,
        fields: &[Value],
    ) -> Result<Fitted<Option<ConstructorAt>>, Refusal> {
        let mut waits = Vec::new();
        let answer = self.constructor_fields_waiting(of, number, fields, &mut waits)?;
        Ok(Fitted::new(answer, waits, true))
    }

    /// `constructor_fields`, with what its fields leave blocked added to
    /// `waits`.
    fn constructor_fields_waiting(
        &mut self,
        of: Value,
        number: usize,
        fields: &[Value],
        waits: &mut crate::writer::applied::Waits,
    ) -> Result<Option<ConstructorAt>, Refusal> {
        let Value::Rigid(rigid) = self.weak_head(of)? else {
            return Ok(None);
        };
        let former = self.state.region()[rigid];
        let Some(constructor) =
            self.state
                .constructor_mention(&self.work, former.mention(), number)
        else {
            return Ok(None);
        };
        let parameters = self.state.parameters(&self.work, former.global())?;
        let (Some(mut telescope), _) = self.fields_of(former, constructor)? else {
            // A constructor with no binder is its value.
            let given = former
                .arguments()
                .unwrap_or(crate::rules::value::Arguments::NONE);
            let value = fields.is_empty().then(|| {
                self.state
                    .region_mut()
                    .rigid(crate::rules::value::RigidNode::new(
                        constructor,
                        (given.count() > 0).then_some(given),
                    ))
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
                Some(field) => self.given_waiting(&mut telescope, *field, waits)?,
                None => break,
            }
        }
        let value = if fields.len() == count as usize {
            let given = former
                .arguments()
                .unwrap_or(crate::rules::value::Arguments::NONE);
            let mut arguments = Vec::with_capacity((parameters + count) as usize);
            for position in 0..parameters {
                arguments.push(
                    self.state
                        .region()
                        .value(given.start() + position)
                        .ok_or(Wrong::Malformed)?,
                );
            }
            arguments.extend_from_slice(fields);
            let arguments = self.state.run_of(&arguments);
            Some(
                self.state
                    .constructed(&self.work, rigid, number, arguments)?,
            )
        } else {
            None
        };
        Ok(Some(ConstructorAt {
            fields: types,
            value,
        }))
    }

    /// Fills an unknown that stood for a part whose walk waited: the
    /// part, walked in the unknown's scope, is its solution, and shows
    /// its type where it was walked at the unknown's. Where it was walked
    /// at another, the answer is the fit of the part's type to the
    /// unknown's, as the rule of a part found where a type is asked
    /// compares them (`checked`), with the comparison it left blocked
    /// beside it (`Fitted`), which whoever filled it goes on from. The
    /// value is given at once, so that comparison is owed at once
    /// (`owed.rs`): the block stands only once conversion finds it equal.
    /// O(1) beside the fit and the type written.
    ///
    /// # Errors
    ///
    /// `Misplaced` where the part was not written in the unknown's scope,
    /// or under its refinement, where the refinement in force is not the
    /// unknown's, or where the part holds events of a walk apart not
    /// placed; `Given` where
    /// the unknown is no open entry or has a value; and what the fit
    /// refuses.
    pub fn fill_unknown(
        &mut self,
        unknown: Unknown,
        mut part: Typed,
    ) -> Result<Fitted<()>, Refusal> {
        if part.depth() != self.work.builder.unknown_depth(unknown) {
            return Err(Wrong::Misplaced.into());
        }
        // The part was walked in the unknown's scope, under its
        // refinement or one around it, and is fitted under that
        // refinement alone (`Check::in_scope_of`): what a branch entered
        // since learned shows nothing of the unknown.
        self.alive(part.made.attempt)?;
        let refined = self.entries.refinement(unknown).flatten();
        if self.entry_environment(unknown) != Some(part.made.environment)
            || self.refinement() != refined
            || !self.state.region().encloses(part.made.refined, refined)
        {
            return Err(Wrong::Misplaced.into());
        }
        // The walk that gives it placed its events where it stood
        // (`Check::taken_up`): none are left to stand here.
        if part.made.logged.is_some_and(|logged| !logged.is_empty()) {
            return Err(Wrong::Misplaced.into());
        }
        let type_ = self
            .entry_type(unknown)
            .ok_or(Wrong::Given(crate::rules::run::Given::NotOpen))?;
        // As the rule of a part found where a type is asked compares
        // (`checked`): a type belongs to a marked sort by its class.
        let waiting = if part.type_() == type_ {
            Vec::new()
        } else {
            match self.has_type_or_waits(part.type_(), type_, |check| {
                check.value(&part).map_err(Refusal::from)
            })? {
                crate::rules::undecided::Compared::Holds => Vec::new(),
                crate::rules::undecided::Compared::Waits(blocked, comparison) => {
                    vec![(blocked, comparison)]
                }
            }
        };
        let fitted = Fitted::owed_now(self, (), waiting);
        // A function or a tuple is bound with the unknown's type, which
        // the part fits.
        let term = self.with_its_type(unknown, part.term());
        self.give_entry(unknown, term, Showing::of_type(type_))?;
        // What the part holds is taken where the unknown was.
        let holding = part.holding_taken();
        self.pending_given(unknown, holding)?;
        Ok(fitted)
    }

    /// Gives up the part a walk taken up gave for an unknown that a
    /// comparison solved while the walk waited, its value compared with
    /// the solution: what the part holds is taken where the unknown was,
    /// as `fill_unknown` takes it, and the answer is the comparison of the
    /// part's value with the solution, the two to be one, owed at once
    /// where conversion leaves it blocked (`Fitted::owed_now`). O(the
    /// holdings of the unknown taken, and the comparison).
    ///
    /// # Errors
    ///
    /// `Misplaced` where the unknown has no solution, or where the part
    /// was not walked in its scope, or made in an attempt given up; and
    /// `Mismatch` where the value and the solution are apart.
    pub fn given_for_solved(
        &mut self,
        unknown: Unknown,
        mut part: Typed,
    ) -> Result<Fitted<()>, Refusal> {
        self.alive(part.made.attempt)?;
        let solution = luminus_terms::Read::solution(&self.work, unknown);
        let environment = self.entry_environment(unknown);
        let (Some(solution), Some(environment)) = (solution, environment) else {
            return Err(Wrong::Misplaced.into());
        };
        if environment != part.made.environment {
            return Err(Wrong::Misplaced.into());
        }
        let found = self.value(&part)?;
        let holding = part.holding_taken();
        self.pending_given(unknown, holding)?;
        self.given_up(part);
        let expected = self.evaluate(solution, environment)?;
        self.level_refused = false;
        let comparison = crate::rules::undecided::Comparison::exact(self, found, expected);
        let waiting = match self.conversion(found, expected)? {
            Conversion::Blocked(blocked) => vec![(blocked, comparison)],
            answer => {
                self.fitted_after(comparison, answer)?;
                Vec::new()
            }
        };
        Ok(Fitted::owed_now(self, (), waiting))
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
        let builder = &mut self.work.builder;
        let depth = builder.unknown_depth(unknown);
        let detached = builder.detach(depth);
        let variable = builder.bind();
        let name = builder.variable(variable);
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
    pub fn written_typed(&mut self, value: Value) -> Result<Typed, Refusal> {
        self.written_typed_naming(value, &[])
    }

    /// A value written back as an operand of the binder that takes it, of
    /// type `expected` where it is known: the term written by quote, typed by the
    /// rules where the part stands, so what it uses is counted at that
    /// binder, as a walk of the finished term counts it. A term
    /// the driver of a finished term only checks, a function or a tuple, is checked
    /// against `expected`, as it stands in the finished term; any other is
    /// inferred, and the rule that takes it compares the type. A part
    /// walked apart (`Check::part_apart`) holds the events.
    /// O(the term written).
    ///
    /// # Errors
    ///
    /// What writing the value back refuses, and what the rules refuse of
    /// the term written.
    pub fn written_operand(
        &mut self,
        value: Value,
        expected: Option<Value>,
    ) -> Result<Typed, Refusal> {
        let term = self.stated_value(value, Value::sort(None), &[])?;
        let environment = self.work.environment_now();
        let reading = std::mem::replace(&mut self.reading_back, true);
        let typed = match expected {
            Some(expected) if !self.inferable_term(term) => self.check(term, environment, expected),
            _ => self.infer(term, environment),
        };
        self.reading_back = reading;
        let typed = typed?;
        self.stands_inside(&typed);
        Ok(typed)
    }

    /// A type written back as `written_typed` does, read as the declared
    /// type of the member in work: where it is a function type, its
    /// binders are the parameters the calls in it are read against
    /// (`termination.rs`, `AwaitedSignature`).
    ///
    /// # Errors
    ///
    /// As `written_typed`.
    pub fn written_signature(
        &mut self,
        value: Value,
        signature: AwaitedSignature,
    ) -> Result<Typed, Refusal> {
        let term = self.stated_value(value, Value::sort(None), &[])?;
        self.written_read_back(term, ReadAs::Signature(signature))
    }

    /// Reads a type written back where the writer stands: the values were
    /// made by rules that compared their parts, so what stays blocked is
    /// handed back (`Check::reading_back`).
    fn written_read_back(&mut self, term: Term, read: ReadAs) -> Result<Typed, Refusal> {
        let environment = self.work.environment_now();
        let reading = std::mem::replace(&mut self.reading_back, true);
        let read = self.read_at(term, environment, read);
        self.reading_back = reading;
        read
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
        value: Value,
        naming: &[(crate::rules::value::Local, luminus_terms::BinderLevel)],
    ) -> Result<Typed, Refusal> {
        let term = self.stated_value(value, Value::sort(None), naming)?;
        self.written_read_back(term, ReadAs::Inferred)
    }

    /// A function type written back with a binder before its own for each
    /// local of `closed`, each local written as its binder, and typed by
    /// the rules over the term written, as `written_typed` is: the type of
    /// a function read where it is written, as the declared type of a
    /// member of its own over the locals it closes over
    /// (`quote_over_locals`), read as the declared type of that member in
    /// work, which `signature` awaits. O(the term written).
    ///
    /// # Errors
    ///
    /// `Stuck` where the type holds an unknown not solved, `Malformed`
    /// where it mentions a local out of the scope that is not among
    /// `closed`, and what the rules refuse of the term written.
    pub fn written_over_locals(
        &mut self,
        type_: Value,
        closed: &[ClosedBinder],
        signature: AwaitedSignature,
    ) -> Result<Typed, Refusal> {
        let term = match quote_over_locals(self, type_, closed) {
            Ok(term) => term,
            Err(Escape::Waits(on)) => return Err(Refusal::Stuck(on)),
            Err(Escape::Wrong(wrong)) => return Err(wrong.into()),
            Err(Escape::OutOfScope | Escape::Occurs) => return Err(Wrong::Malformed.into()),
        };
        self.written_read_back(term, ReadAs::Signature(signature))
    }

    /// The type of a sequence, which the other branches of a statement
    /// that takes a value apart give: the type expected of it, or, where
    /// none is, an unknown type it then has. The rule of a hole, for the
    /// type of a sequence.
    ///
    /// # Errors
    ///
    /// None yet: making an unknown refuses nothing.
    pub fn sequence_type(&mut self, sequence: &mut Sequence) -> Result<Expected, Refusal> {
        if let Some(expected) = sequence.expected() {
            return Ok(expected);
        }
        let (_, term) = self.unknown_here(Value::sort(None))?;
        let environment = self.work.environment_now();
        let type_ = self.evaluate(term, environment)?;
        let expected = self.expected(type_);
        sequence.set_expected(expected);
        Ok(expected)
    }

    /// A value written back as the part a rule asked for at a type: a
    /// parameter a constructor takes from the type expected, a side of a
    /// cast. The term is the value written, by quote, and the type read
    /// off the value is fitted to the type asked (`fitted_by_its_type`),
    /// so a value of another type is refused here and not at the
    /// definition; a function, whose type is not on its head, is checked
    /// where its term is walked. This is the one door of the typed terms.
    ///
    /// # Errors
    ///
    /// `Unfitted`, and what writing the value back refuses.
    pub fn written_back(
        &mut self,
        value: Value,
        expected: Expected,
    ) -> Result<Fitted<Typed>, Refusal> {
        self.asked_at(expected)?;
        let mut waits = Vec::new();
        self.fitted_by_its_type(value, expected.type_(), &mut waits)?;
        let mentions = self.recursion.own_written;
        let term = self.stated_value(value, expected.type_(), &[])?;
        // Where nothing is counted, the driver of a finished term reads the part
        // there, and logs what it mentions of the block in work; so does
        // this, as no rule walked it. Where code runs, the value is one a
        // rule walked where it stood.
        if self.recursion.own_written != mentions && self.count.erased > 0 {
            let environment = self.work.environment_now();
            self.written_read(term, environment)?;
        }
        let typed = self.written_here(term, expected.type_());
        // The term is the value written: the rule that takes it reads the
        // value it was written from, which a comparison then meets as it
        // stands elsewhere, and not one evaluated again from the term.
        typed
            .value
            .set(Some((value, self.state.region().dropped())));
        Ok(Fitted::new(typed, waits, true))
    }

    /// The rule of a part bound in front of the statement in work: a
    /// statement of the sequence that binds a name, unnamed in the
    /// source, to the part, of the type the rule found for it, which the
    /// statement states. The answer is the binding; the name's binder is
    /// open in the writer, and the scope stands inside it. A `constant`
    /// is a part the checker computed (`Check::computed`). `began` is
    /// where the walk of the part began: the name is closed where what
    /// was walked since is, as the rules read the statement, and what was
    /// typed since is what the name binds: a call that is no term makes
    /// it a new value, one that leans on a member not decided yet makes it
    /// lean so, and from here on neither is counted unbound but in what
    /// the sequence holds. The answer is the binding.
    ///
    /// # Errors
    ///
    /// `Misplaced`, `Malformed` where the sequence has no name left, and
    /// what writing the type back refuses.
    pub fn bind_in_front(
        &mut self,
        sequence: &mut Sequence,
        (mut part, began): (Typed, crate::rules::count::Began),
        name: Option<&str>,
        constant: bool,
    ) -> Result<Value, Refusal> {
        self.began_taken(&began)?;
        let mark = began.raised();
        let verdict = self.verdict_since(mark);
        let members = self.undecided_since(mark).to_vec();
        let members = &members[..];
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
        let name = name.map(|name| self.work.builder.name(name));
        self.named_in(sequence, name);
        sequence.hold(self, verdict, members);
        self.bound_since(mark);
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
        sequence: &mut Sequence,
        part: &Typed,
        began: crate::rules::count::Began,
        name: Option<&str>,
    ) -> Result<(Value, Reserved), Refusal> {
        self.began_taken(&began)?;
        self.alive(part.made.attempt)?;
        let type_ = part.type_();
        let stated = self.stated_value(type_, Value::sort(None), &[])?;
        self.room(sequence, 1);
        let binding = self.state.region_mut().local(type_);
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
        let name = name.map(|name| self.work.builder.name(name));
        self.named_in(sequence, name);
        // The value of the name, until the part decides what it is.
        let (value, term) = self.unknown_here(type_)?;
        let environment = self.work.environment_now();
        let read = self.evaluate(term, environment)?;
        self.state.region_mut().set_value(local, Some(read));
        // A function whose body holds the statement leans on it until it
        // is settled: a call through the function asks then whether the
        // part gave a new value (`Check::leaned_decided`).
        self.count.leans.push(Leaned::Reserved(value));
        Ok((
            binding,
            Reserved {
                part: part.term(),
                environment: part.made.environment,
                value,
                local,
            },
        ))
    }

    /// Decides what the name of a statement reserved in front is, once
    /// its part was walked, by what the walk typed (`WalkGave`): a
    /// binding of the part, a new value, or a binding that leans on
    /// `members`, not decided yet. O(1).
    ///
    /// # Errors
    ///
    /// `Misplaced` where the part is of another scope than the statement.
    pub fn settle_reserved(
        &mut self,
        reserved: Reserved,
        gave: &crate::rules::count::WalkGave,
    ) -> Result<(), Refusal> {
        self.alive(gave.attempt())?;
        let (verdict, members) = (gave.verdict(), gave.members());
        let local = reserved.local;
        let depth = self.work.builder.unknown_depth(reserved.value);
        // The binder of the name, the innermost of the scope of the value.
        let name = depth.innermost().ok_or(Wrong::Misplaced)?;
        let detached = self.work.builder.detach(depth);
        let term = match verdict {
            // A new value: nothing read the value of the name, which had
            // none, and the value of the name is the name itself.
            Verdict::NoTerm => {
                self.state.region_mut().set_value(local, None);
                Some(self.work.builder.at(name))
            }
            Verdict::Term | Verdict::Undecided => {
                let (term, made) = self.work.raise(reserved.part, name.outside());
                if let Some(made) = made {
                    let type_ = self.state.region()[local].type_();
                    self.give_part(made, reserved.part, type_, reserved.environment);
                    self.made_as(made, crate::rules::entries::MadeAs::Raised);
                }
                Some(term)
            }
        };
        self.work.builder.attach(detached);
        let term = term.ok_or(Wrong::Misplaced)?;
        if verdict == Verdict::Undecided {
            let kept = &mut self.memos.provisional;
            let start = kept.len() as u32;
            kept.extend_from_slice(members);
            let end = kept.len() as u32;
            self.state
                .region_mut()
                .set_provisional(local, Some((start, end)));
        }
        // The name and the part are each of the type of the name, at
        // which `reserve` made the entry: the statement shows it.
        let shown = self.state.region()[local].type_();
        self.give_entry(reserved.value, term, Showing::of_type(shown))?;
        self.reserved_gave(reserved.value, verdict, members);
        Ok(())
    }
}

impl<'s> Check<'s> {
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
    pub fn decide_late(&mut self, binding: Value) -> Result<Option<Late>, Refusal> {
        let Value::Local(local) = binding else {
            return Ok(None);
        };
        let node = self.state.region()[local];
        let (Some(value), Some((start, end))) = (node.value(), node.provisional()) else {
            return Ok(None);
        };
        let members = self.memos.provisional[start as usize..end as usize].to_vec();
        // The value as a term, and the name, of the scope inside it, where
        // the unknown stands.
        let term = self.stated_value(value, node.type_(), &[])?;
        let builder = &mut self.work.builder;
        let name = builder.at(builder.depth().innermost().expect("a binder is open"));
        let (unknown, mention) = self.unknown_here(node.type_())?;
        let environment = self.work.environment_now();
        let read = self.evaluate(mention, environment)?;
        let region = self.state.region_mut();
        region.set_value(local, Some(read));
        region.set_provisional(local, None);
        Ok(Some(Late {
            local,
            members,
            value: term,
            name,
            unknown,
        }))
    }

    /// Decides a binding set aside by `decide_late`, once the members it
    /// leans on are, each an action where `acts` says, or a statement
    /// reserved in front as what its part gave: the call it binds gives
    /// a new value where one of them is an action, and the name has no
    /// value; otherwise its value is the call. What is not decided then
    /// is no action. Solving the unknown wakes what waited on it. O(what
    /// the members lean on) past giving the entry its value.
    ///
    /// # Errors
    ///
    /// What giving the entry its value refuses (`Check::give_entry`).
    pub fn settle_late(&mut self, late: Late, acts: &[bool]) -> Result<(), Refusal> {
        let new_value = late
            .members
            .iter()
            .any(|leaned| self.leaned_decided_as(*leaned, acts));
        let term = match new_value {
            true => {
                self.state.region_mut().set_value(late.local, None);
                late.name
            }
            false => late.value,
        };
        // The name and its value are each of the type of the binding, at
        // which `decide_late` made the entry: the binding shows it.
        let shown = self.state.region()[late.local].type_();
        self.give_entry(late.unknown, term, Showing::of_type(shown))
    }
}

/// A binding set aside until the end of its block (`Check::decide_late`):
/// its name, the members its call leans on, its value written back and the
/// name itself, each a term of the scope of the unknown that stands for
/// the name's value.
#[derive(Debug)]
#[must_use]
pub struct Late {
    local: crate::rules::value::Local,
    members: Vec<Leaned>,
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
/// and the one that stands for the value of its name.
#[derive(Debug)]
#[must_use]
pub struct Reserved {
    part: Term,
    /// The environment the part was typed in.
    environment: Environment,
    value: Unknown,
    local: crate::rules::value::Local,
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
    pub fn local(&self) -> crate::rules::value::Local {
        self.local
    }
}

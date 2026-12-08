//! What a rule of typing writes back beside its node: the environment of
//! the binders it names, a value stated under them, a sort, and an
//! unknown in the scope of another.
//!
//! Time: O(the binders named) beside what quote costs. Space: the terms
//! written.

use crate::kernel::entries::OpenEntriesForRules;
use crate::kernel::entries::{ReadAs, ReadsBack};
use crate::kernel::layer::LayerReadsForRules;
use crate::kernel::layer::Typing;
use crate::kernel::readback::quote::Escape;
use crate::kernel::readback::quote::quote_stated;
use crate::kernel::reads::TypingReads;
use crate::kernel::scope::Sequence;
use crate::kernel::steps::in_attempt::InAttempt;
use crate::kernel::steps::waiting::Compared;
use crate::kernel::steps::waiting::Fitted;
use crate::kernel::typed::Expected;
use crate::kernel::typed::Typed;
use crate::kernel::types::TypesForRules;
use crate::value::Environment;
use crate::value::LiteralNode;
use crate::value::Value;
use luminus_rules_block_in_work::layer::HoldsWork;
use luminus_rules_block_in_work::run::Refusal;
use luminus_rules_block_in_work::run::Wrong;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::CallsForRules;
use luminus_rules_conversion::rules_only::SitesForRules;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_rules_conversion::undecided::Blocked;
use luminus_rules_conversion::undecided::Comparison;
use luminus_rules_use_count::layer::{HoldsCountKept, HoldsCounting, ReadsCountKept};
use luminus_rules_use_count::rules_only::EntriesForRules;
use luminus_rules_use_count::rules_only::LogForRules;
use luminus_terms::Target as Import;
use luminus_terms::Term;
use luminus_terms::Unknown;
use luminus_values::value::ValueForm;

/// An unknown made for a binder left out ahead of its turn
/// (`Typing::hole_ahead`): only the rules make one, and its part is
/// written in the binder's turn (`Typing::found_value`).
#[derive(Clone, Copy, Debug)]
pub struct MadeAhead {
    unknown: Unknown,
    term: Term,
    type_: Value,
    value: Value,
}

impl MadeAhead {
    /// Its value, the unknown in the scope it was made in.
    #[must_use]
    pub fn value(&self) -> Value {
        self.value
    }
}

impl<'s> Typing<'_, 's> {
    /// A new unknown of a type where the writer stands, whose scope is
    /// `environment`: a value at each level the writer has a binder
    /// (`Check::entry_made`). O(1).
    fn unknown_in(
        &mut self,
        type_: Value,
        environment: Environment,
    ) -> Result<(Unknown, Term), Wrong> {
        let (unknown, term) = self.writer.builder.unknown();
        let refined = self.converting().refinement();
        self.working()
            .entry_made(unknown, type_, (environment, refined))?;
        self.counting()
            .made_as(unknown, luminus_rules_block_in_work::entries::MadeAs::Here);
        Ok((unknown, term.term()))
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
    pub(super) fn environment_naming(
        &mut self,
        naming: &[(crate::value::Local, luminus_terms::BinderLevel)],
    ) -> Result<Environment, Wrong> {
        let now = self.writer.environment_now();
        let (outside, depth) = (self.machine.region().depth(now), self.writer.depth());
        let Some(count) = depth.binders_since(outside).filter(|count| *count > 0) else {
            return Ok(now);
        };
        let run = self.machine.values().reserve(count as usize);
        let opened = depth.binders().filter(|level| !outside.sees(*level));
        for (position, level) in opened.enumerate() {
            let &(local, _) = naming
                .iter()
                .find(|&&(_, at)| at == level)
                .ok_or(Wrong::malformed())?;
            self.machine
                .values()
                .give(run, position as u32, Value::local(local));
        }
        let frame = self.machine.values().frame_over(now, run);
        Ok(Environment::of(now, frame, count))
    }

    /// A sort at a level of its own, which no term writes: the sort of
    /// some type not known yet, which the type found raises. A level no
    /// term writes is eliminated where the block states its levels
    /// (`luminus_universe_levels`, `recorded.rs`). O(1).
    fn some_sort(&mut self) -> Result<Value, Wrong> {
        let site = self.converting().new_site()?;
        let root = self.machine.root();
        let level = self.machine.sort_level(self.writer, root, site)?;
        Ok(Value::sort_at(None, level))
    }
}

impl<'s> Typing<'_, 's> {
    /// The type of a value, read off its head: a variable's, a neutral's
    /// and what a declared member gives (`type_of_waiting`), a member or
    /// a constructor at its arguments, an unknown's, a literal's and a
    /// sort's. None for a form whose type is not on its head: a function,
    /// a tuple, a function type, a tuple type. O(the arguments of the
    /// head).
    ///
    /// # Errors
    ///
    /// What reading the declared type refuses.
    // tidy(decides type_of_waiting): the type of a value a proposer applies or fits to a binder
    // tidy(as_it_stands): a value read by its form once a value that waits was read above
    // (`type_of_waiting`)
    pub fn type_of_value(&mut self, value: Value) -> Result<Option<Value>, Refusal> {
        // A mention of a definition is read before it is forced, which
        // opens it to its body: a function, whose type is not on its head.
        if let Some(type_) = self.converting().type_of_waiting(value)? {
            return Ok(Some(type_));
        }
        let forced = self.converting().force(value)?;
        if let Some(type_) = self.converting().type_of_waiting(forced)? {
            return Ok(Some(type_));
        }
        if let Some(node) = forced.as_it_stands().application(self.machine.region()) {
            let declared = self.machine.declared_type(self.writer, node.mention())?;
            return Ok(match node.arguments() {
                None => Some(declared),
                Some(given) => {
                    let Some(closure) = self.converting().settled_head(declared)?.function_type()
                    else {
                        return Err(Wrong::malformed().into());
                    };
                    let mut telescope = self.converting().telescope_of(closure)?;
                    for position in 0..given.count() {
                        let argument = self
                            .machine
                            .region()
                            .argument(given, position)
                            .ok_or(Wrong::malformed())?;
                        self.converting().give(&mut telescope, argument)?;
                    }
                    Some(self.converting().call_result(forced, &telescope)?)
                }
            });
        }
        Ok(match forced.as_it_stands() {
            ValueForm::Sort(_, level) => Some(Value::sort_at(
                None,
                self.machine.values().raised(level, 1)?,
            )),
            ValueForm::Unknown(flexible) => {
                let unknown = self.machine.region()[flexible].unknown();
                self.entries.type_of(unknown)
            }
            ValueForm::Literal(literal) => Some(match self.machine.region()[literal] {
                LiteralNode::Natural { of, .. }
                | LiteralNode::Offset { of, .. }
                | LiteralNode::List { of, .. } => Value::rigid(of),
                LiteralNode::Word { of, .. } => of,
            }),
            // A function, a tuple, a function type or a tuple type: its
            // type is not on its head. A function is checked against a
            // type, never inferred (`fitted`). A member applied, a local
            // and a neutral are read above (`type_of_waiting`).
            ValueForm::Rigid(_)
            | ValueForm::Neutral(_)
            | ValueForm::Constructed(_)
            | ValueForm::FunctionType(_)
            | ValueForm::Function(_)
            | ValueForm::TupleType(_)
            | ValueForm::Tuple(_)
            | ValueForm::Local(_)
            | ValueForm::Suspended(_)
            | ValueForm::Over(_) => None,
        })
    }

    /// A new unknown of the scope of another, `other`, of a type, to
    /// stand for `stands_for`, of a deeper scope. O(1).
    pub(super) fn unknown_beside(
        &mut self,
        other: Unknown,
        stands_for: Unknown,
        type_: Value,
    ) -> Result<Unknown, Wrong> {
        let builder = &mut self.writer.builder;
        let depth = builder.unknown_depth(other);
        let detached = builder.detach(depth);
        let (unknown, _) = builder.unknown();
        builder.attach(detached);
        // It stands in the other's scope, under the other's refinement.
        let environment = self.entry_environment(other).unwrap_or(Environment::EMPTY);
        let refined = self.entries.refinement(other).flatten();
        self.working()
            .entry_made(unknown, type_, (environment, refined))?;
        self.counting().made_as(
            unknown,
            luminus_rules_block_in_work::entries::MadeAs::Beside {
                scope: other,
                stands_for,
            },
        );
        Ok(unknown)
    }
}

impl<'s> Typing<'_, 's> {
    /// A term a rule of the writer wrote at the scope now, at the type
    /// the rule gives it: an unknown, a value written back.
    fn written_here(&mut self, term: Term, type_: Value) -> Typed {
        let environment = self.writer.environment_now();
        self.part_now(term, type_, environment)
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
        // Under a lambda, its solution is read here for what it captures
        // (`Check::give_checked`).
        self.count_kept_mut().entry_made_here(unknown);
        Ok((unknown, self.written_here(term, type_)))
    }

    /// An unknown of the scope now, made for a binder left out ahead of
    /// its turn, where the place of a call meets its result
    /// (`InAttempt::<Asking>::result_before`): its part is written in the
    /// binder's turn (`found_value`), so it stands where that binder's
    /// argument does. O(1).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub(crate) fn hole_ahead(&mut self, type_: Value) -> Result<MadeAhead, Wrong> {
        let (unknown, term) = self.unknown_here(type_)?;
        self.count_kept_mut().entry_made_here(unknown);
        let part = self.written_here(term, type_);
        let value = self.value(&part)?;
        Ok(MadeAhead {
            unknown,
            term,
            type_,
            value,
        })
    }

    /// The rule of a value the source leaves to the checker, a `_` it
    /// wrote or a binder a call leaves out: a new unknown, as `hole`, or
    /// the one made ahead of the binder's turn (`hole_ahead`), which
    /// stands only where the program asks no value (`language/syntax.md`,
    /// Application, What is left out, Holes). Where a value given here is
    /// in the program it is refused, whatever unification or a stage
    /// gives it: at once where the class is known, and at the replay
    /// where it waits. O(1) beside `hole`.
    ///
    /// # Errors
    ///
    /// What reading the class of the position's type refuses.
    pub fn found_value(
        &mut self,
        ahead: Option<MadeAhead>,
        expected: Expected,
        found: luminus_rules_use_count::log::FoundFor,
    ) -> Result<(Unknown, Typed), Refusal> {
        let (unknown, typed) = match ahead {
            None => self.hole(expected)?,
            Some(made) => {
                self.asked_at(expected)?;
                (made.unknown, self.written_here(made.term, made.type_))
            }
        };
        self.counting()
            .found_here(unknown, expected.type_(), found)?;
        Ok((unknown, typed))
    }

    /// The rule of a hole where a type is asked: a new unknown that is
    /// some type. O(1).
    ///
    /// # Errors
    ///
    /// None yet: making an unknown refuses nothing.
    pub fn type_hole(&mut self) -> Result<(Unknown, Typed), Refusal> {
        let any = self.any_type()?;
        self.hole(any)
    }

    /// Some type not known yet, as the type a part is asked at: the sort
    /// a type hole is of, for a type whose own type is not known to be a
    /// sort yet, which a placeholder stands for. O(1).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn any_type(&mut self) -> Result<Expected, Wrong> {
        let any = self.some_sort()?;
        Ok(self.expected(any))
    }

    /// The type of a sequence, which the other branches of a statement
    /// that takes a value apart give: the type expected of it, or, where
    /// none is, an unknown type it then has. The rule of a hole, for the
    /// type of a sequence.
    ///
    /// # Errors
    ///
    /// `Misplaced` where the sequence was opened in an attempt given up.
    pub fn sequence_type(
        &mut self,
        sequence: &mut InAttempt<Sequence>,
    ) -> Result<Expected, Refusal> {
        let sequence = sequence.open(&*self.work)?;
        if let Some(expected) = sequence.expected() {
            return Ok(expected);
        }
        let (_, term) = self.unknown_here(Value::sort(None))?;
        let environment = self.writer.environment_now();
        let type_ = self.working().evaluate(term, environment)?;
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
        let mentions = self.kept.own_written();
        let term = self.stated_value(value, expected.type_(), &[])?;
        // Where nothing is counted, the driver of a finished term reads the part
        // there, and logs what it mentions of the block in work; so does
        // this, as no rule walked it. Where code runs, the value is one a
        // rule walked where it stood.
        if self.kept.own_written() != mentions && self.count_kept().position_here().erased() {
            let environment = self.writer.environment_now();
            self.written_read(term, environment)?;
        }
        let typed = self.written_from(term, expected.type_(), value);
        Ok(Fitted::new(typed, waits, true))
    }
}

impl<'s> Typing<'_, 's> {
    /// That a value is of the type `binder` where its type is read off it;
    /// a value whose type is not on its head is left to whoever walks the
    /// term it is written as (`written_back`).
    fn fitted_by_its_type(
        &mut self,
        value: Value,
        binder: Value,
        waits: &mut Waits,
    ) -> Result<(), Refusal> {
        match self.type_of_value(value)? {
            Some(found) => self.type_fitted(value, found, binder, waits),
            None => Ok(()),
        }
    }
}

impl<'s> Typing<'_, 's> {}

/// What a comparison of the proposer's application left blocked: the
/// pairs and the two types, which its asker goes on from (`Fitted`).
pub type Waits = Vec<(Blocked, Comparison)>;

/// What of this module the layers of the rules above the count run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export it.
/// Each method is written once, in the `impl` below.
pub trait WritesForRules<'s> {
    /// A value a node states, written back in the scope now: the type of
    /// a statement, a motive, the type of a hypothesis. Where the value
    /// holds an unknown that is not written yet, an entry stands for it,
    /// and the two are kept for the driver to make one once what the
    /// value waits on is given, owed (`Check::take_owed`).
    ///
    /// # Errors
    ///
    /// What writing the value back refuses.
    fn stated_value(
        &mut self,
        value: Value,
        type_: Value,
        naming: &[(crate::value::Local, luminus_terms::BinderLevel)],
    ) -> Result<Term, Refusal>;

    /// The site a mention of a member of another block is read at, where
    /// its block has levels: no term is written for the mention, so the
    /// block is told what its site mentions, and a value read through it
    /// is written back by the path of the site.
    fn member_site(&mut self, target: Import) -> Result<Option<luminus_terms::Site>, Wrong>;

    /// A new unknown of a type in the scope now, as a term and its value;
    /// whoever runs the rules says what fills it.
    fn unknown_here(&mut self, type_: Value) -> Result<(Unknown, Term), Wrong>;

    /// Reads a term written back from a value by the driver of a finished
    /// term, where nothing is counted: no rule wrote it, and the mentions
    /// and the calls it holds of members of the block in work whose cycle
    /// is not whole are logged so (`termination.rs`), as a rule logs
    /// them. O(the term).
    fn written_read(&mut self, term: Term, environment: Environment) -> Result<(), Wrong>;

    /// A value of a type found where a type is asked, as a part a rule
    /// takes (`Check::checked`): a type belongs to a marked sort by its
    /// class, and a comparison that meets an unknown is added to `waits`.
    fn type_fitted(
        &mut self,
        value: Value,
        found: Value,
        binder: Value,
        waits: &mut Waits,
    ) -> Result<(), Refusal>;
}

impl<'s> WritesForRules<'s> for Typing<'_, 's> {
    #[doc(hidden)]
    // tidy(as_it_stands): the type of an entry made for a value that waits: the lowest sort of no
    // class is raised to a sort of its own, and every other type, an unknown among them, is given
    // as it is
    fn stated_value(
        &mut self,
        value: Value,
        type_: Value,
        naming: &[(crate::value::Local, luminus_terms::BinderLevel)],
    ) -> Result<Term, Refusal> {
        match quote_stated(self, value, naming) {
            // The casts of rows the quote wrote with their proofs are
            // read by the rules of `cast` and of `ap` (`RowCast`).
            Ok((term, casts)) => {
                for cast in casts {
                    let read = ReadAs::Checked(cast.to);
                    let _read = self.read_at(cast.term, cast.environment, read, false)?;
                }
                Ok(term)
            }
            Err(Escape::Waits(on)) => {
                // The entry stands where the writer does, under the
                // rule's binders, which its scope holds; its value is
                // read there, so the pair kept compares it with the value
                // stated over the same locals.
                let environment = self.environment_naming(naming)?;
                // A type that waits is of some sort, at a level of its
                // own: the type the entry is given raises it.
                let type_ = match type_.as_it_stands() {
                    ValueForm::Sort(None, level)
                        if level == luminus_rules_conversion::level::Found::LOWEST =>
                    {
                        self.some_sort()?
                    }
                    other @ (ValueForm::Sort(..)
                    | ValueForm::FunctionType(_)
                    | ValueForm::Function(_)
                    | ValueForm::Rigid(_)
                    | ValueForm::Constructed(_)
                    | ValueForm::TupleType(_)
                    | ValueForm::Tuple(_)
                    | ValueForm::Local(_)
                    | ValueForm::Unknown(_)
                    | ValueForm::Neutral(_)
                    | ValueForm::Suspended(_)
                    | ValueForm::Over(_)
                    | ValueForm::Literal(_)) => Value::from(other),
                };
                let (entry, term) = self.unknown_in(type_, environment)?;
                let written = self.working().evaluate(term, environment)?;
                self.stated_waits_on(entry, written, value, on);
                Ok(term)
            }
            Err(Escape::Wrong(wrong)) => Err(wrong.into()),
            // Quote gives no entry: no type is checked here.
            Err(Escape::OutOfScope | Escape::Occurs | Escape::OtherType) => {
                Err(Wrong::malformed().into())
            }
        }
    }

    fn member_site(&mut self, target: Import) -> Result<Option<luminus_terms::Site>, Wrong> {
        let Import::Imported(import) = target else {
            return Ok(None);
        };
        let (block, _) = luminus_terms::Imports::imported(self.writer, import);
        if !block.has_levels() {
            return Ok(None);
        }
        let site = self.converting().new_site()?;
        self.writer.builder.mention_read_at(site, import);
        Ok(Some(site))
    }

    fn unknown_here(&mut self, type_: Value) -> Result<(Unknown, Term), Wrong> {
        let environment = self.writer.environment_now();
        self.unknown_in(type_, environment)
    }

    fn written_read(&mut self, term: Term, environment: Environment) -> Result<(), Wrong> {
        let read = self.read_at(term, environment, ReadAs::Inferred, false);
        match read {
            Ok(_) | Err(Refusal::Stuck(_)) => Ok(()),
            Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => Err(wrong),
        }
    }

    fn type_fitted(
        &mut self,
        value: Value,
        found: Value,
        binder: Value,
        waits: &mut Waits,
    ) -> Result<(), Refusal> {
        match self.has_type_or_waits(found, binder, |_| Ok::<_, Refusal>(value)) {
            Ok(Compared::Holds) => Ok(()),
            Ok(Compared::Waits(blocked, comparison)) => {
                waits.push((blocked, comparison));
                Ok(())
            }
            Err(refusal) if refusal.is_mismatch() => Err(refusal.unfitted()),
            Err(refusal) => Err(refusal),
        }
    }
}

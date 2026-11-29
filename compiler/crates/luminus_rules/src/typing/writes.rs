//! What a rule of typing writes back beside its node: the environment of
//! the binders it names, a value stated under them, a sort, and an
//! unknown in the scope of another.
//!
//! Time: O(the binders named) beside what quote costs. Space: the terms
//! written.

use crate::typing::layer::Typing;
use crate::typing::quote::Escape;
use crate::typing::quote::Target;
use crate::typing::quote::quote_naming;
use crate::value::Elimination;
use crate::value::Environment;
use crate::value::Head;
use crate::value::LiteralNode;
use crate::value::Value;
use luminus_terms::Target as Import;
use luminus_terms::Term;
use luminus_terms::Unknown;
use luminus_work::run::Refusal;
use luminus_work::run::Wrong;

impl<'s> Typing<'s> {
    /// A new unknown of a type where the writer stands, whose scope is
    /// `environment`: a value at each level the writer has a binder
    /// (`Check::entry_made`). O(1).
    pub(crate) fn unknown_in(
        &mut self,
        type_: Value,
        environment: Environment,
    ) -> Result<(Unknown, Term), Wrong> {
        let (unknown, term) = self.work.builder.unknown();
        let refined = self.refinement();
        self.entry_made(unknown, type_, (environment, refined))?;
        self.made_as(unknown, luminus_work::entries::MadeAs::Here);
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
        naming: &[(crate::value::Local, luminus_terms::BinderLevel)],
    ) -> Result<Environment, Wrong> {
        let now = self.work.environment_now();
        let (outside, depth) = (self.state.region().depth(now), self.work.depth());
        let Some(count) = depth.binders_since(outside).filter(|count| *count > 0) else {
            return Ok(now);
        };
        let start = self.state.values().reserve(count as usize).start();
        let opened = depth.binders().filter(|level| !outside.sees(*level));
        for (position, level) in opened.enumerate() {
            let &(local, _) = naming
                .iter()
                .find(|&&(_, at)| at == level)
                .ok_or(Wrong::Malformed)?;
            self.state
                .values()
                .give(start + position as u32, Value::Local(local));
        }
        let frame = self.state.values().frame_over(now, start);
        Ok(Environment::of(now, frame, count))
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
        naming: &[(crate::value::Local, luminus_terms::BinderLevel)],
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
                    Value::Sort(None, level)
                        if level == luminus_conversion::level::Found::LOWEST =>
                    {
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

    /// A sort at a level of its own, which no term writes: the sort of
    /// some type not known yet, which the type found raises. A level no
    /// term writes is eliminated where the block states its levels
    /// (`luminus_levels`, `recorded.rs`). O(1).
    pub(crate) fn some_sort(&mut self) -> Result<Value, Wrong> {
        let site = self.new_site()?;
        let root = self.state.root();
        let level = self.evaluating(|machine, work| machine.sort_level(work, root, site))?;
        Ok(Value::Sort(None, level))
    }
}

impl<'s> Typing<'s> {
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
    pub fn type_of_value(&mut self, value: Value) -> Result<Option<Value>, Refusal> {
        // A mention of a definition is read before it is forced, which
        // opens it to its body: a function, whose type is not on its head.
        if let Some(type_) = self.type_of_waiting(value)? {
            return Ok(Some(type_));
        }
        let forced = self.force(value)?;
        if let Some(type_) = self.type_of_waiting(forced)? {
            return Ok(Some(type_));
        }
        Ok(match forced {
            Value::Sort(_, level) => Some(Value::Sort(None, self.state.values().raised(level, 1)?)),
            Value::Rigid(rigid) => {
                let node = self.state.region()[rigid];
                let declared =
                    self.evaluating(|machine, work| machine.declared_type(work, node.mention()))?;
                match node.arguments() {
                    None => Some(declared),
                    Some(given) => {
                        let Value::FunctionType(closure) = self.weak_head(declared)? else {
                            return Err(Wrong::Malformed.into());
                        };
                        let mut telescope = self.telescope_of(closure)?;
                        for position in 0..given.count() {
                            let argument = self
                                .state
                                .region()
                                .value(given.start() + position)
                                .ok_or(Wrong::Malformed)?;
                            self.give(&mut telescope, argument)?;
                        }
                        Some(self.call_result(Value::Rigid(rigid), &telescope)?)
                    }
                }
            }
            Value::Unknown(flexible) => {
                let unknown = self.state.region()[flexible].unknown();
                self.entries.type_of(unknown)
            }
            // An unknown applied to values: the result of its type, a
            // function type, at them.
            Value::Neutral(neutral) => {
                let node = self.state.region()[neutral];
                let (Head::Unknown(flexible), None, Some(Elimination::Apply(given))) =
                    (node.head(), node.of(), node.elimination())
                else {
                    return Ok(None);
                };
                let unknown = self.state.region()[flexible].unknown();
                let Some(type_) = self.entries.type_of(unknown) else {
                    return Ok(None);
                };
                let Value::FunctionType(closure) = self.weak_head(type_)? else {
                    return Ok(None);
                };
                let mut telescope = self.telescope_of(closure)?;
                for position in 0..given.count() {
                    let argument = self
                        .state
                        .region()
                        .value(given.start() + position)
                        .ok_or(Wrong::Malformed)?;
                    self.give(&mut telescope, argument)?;
                }
                Some(self.result(&telescope)?)
            }
            Value::Literal(literal) => Some(match self.state.region()[literal] {
                LiteralNode::Natural { of, .. }
                | LiteralNode::Offset { of, .. }
                | LiteralNode::List { of, .. } => Value::Rigid(of),
                LiteralNode::Word { of, .. } => of,
            }),
            // A function, a tuple, a function type or a tuple type: its
            // type is not on its head. A function is checked against a
            // type, never inferred (`fitted`).
            _ => None,
        })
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
        self.made_as(unknown, luminus_work::entries::MadeAs::Beside(other));
        Ok(unknown)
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
}

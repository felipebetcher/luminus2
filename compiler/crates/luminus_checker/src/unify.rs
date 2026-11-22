//! The unification of indices (`language/syntax.md`, `match`,
//! Unification): whether a constructor fits the type of a scrutinee, and
//! what its branch learns where it does.
//!
//! The equations are taken in order, each side read at its weak head
//! under what is solved so far. Each rule asks first that the two sides
//! have one type; then, in this order:
//!
//! - **Deletion.** The two sides convert: the equation is dropped (K).
//! - **Solution.** One side is a variable the other does not mention,
//!   nor the type of a variable of it bound after: the variable is solved
//!   as the other side. Of two variables the one bound later is solved.
//! - **Cycle.** The other side holds the variable under constructors
//!   only: no unifier.
//! - **Injectivity.** One constructor applied twice, or two tuples: an
//!   equation for each pair of fields, after the others.
//! - **Conflict.** Two constructors of one `type`: no unifier.
//!
//! An equation no rule fits is left, in order. A variable solved is a
//! refinement (`values.rs`): nothing is written into a value, and what
//! is solved is read where a head is read. Each rule is an equivalence
//! (Cockx, Devriese and Piessens, "Unifiers as equivalences", ICFP 2016),
//! so a constructor with no unifier has no value at the type, and nothing
//! is searched or undone.
//!
//! Time: each step one comparison, or one walk of the side a variable is
//! solved as and of the types of the variables bound after it that it
//! meets; a solution starts the list again, so O(solutions × equations)
//! steps. Space: the equations.

use crate::World;
use crate::convert::{Comparison, Converting, Levels};
use crate::evaluate::Reader;
use crate::values::{Closure, Elimination, Global, Head, Node, Refinements, Statement, Value};
use crate::waiting::RunFromPlain;
use crate::waiting::Work;
use crate::world::{Context, Wrong};
use luminus_terms::{Declaration, Read as _};

/// Two values a branch takes to be one, each with its type.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Equation {
    pub left: Value,
    pub right: Value,
    pub left_type: Value,
    pub right_type: Value,
}

/// What one rule does with one equation.
enum Step {
    /// No rule fits it now.
    Waits,
    Dropped,
    /// Dropped, with a variable solved: an equation that waited may fit
    /// a rule now.
    Solved,
    /// Replaced by these, which go after the others.
    Split(Vec<Equation>),
    Never,
}

/// Where a variable stands in a value.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Occurs {
    No,
    /// Under something that may compute: the equation waits.
    Somewhere,
    /// Under constructors only: the value is no part of itself.
    UnderConstructors,
}

/// A unification in work: what it reads, its refinements growing as it
/// solves, and the variables in scope.
pub struct Unifying<'w, 'b> {
    pub reader: Reader<'w, 'b>,
    pub context: Context,
}

impl<'w, 'b> Unifying<'w, 'b> {
    pub fn new(reader: Reader<'w, 'b>, context: Context) -> Unifying<'w, 'b> {
        let depth = reader.world.depth(context);
        Unifying {
            reader: Reader {
                context,
                depth,
                ..reader
            },
            context,
        }
    }

    fn world(&self) -> &'w World<'b> {
        self.reader.world
    }

    /// What is solved so far.
    pub fn refinements(&self) -> Refinements {
        self.reader.refinements
    }

    /// The equations no rule fits, where they have a unifier; none where
    /// they have none.
    pub fn unify(
        &mut self,
        work: &mut Work<'_>,
        mut equations: Vec<Equation>,
    ) -> Result<Option<Vec<Equation>>, Wrong> {
        let mut at = 0;
        while at < equations.len() {
            work.step()?;
            match self.step(work, equations[at])? {
                Step::Waits => at += 1,
                Step::Dropped => {
                    equations.remove(at);
                }
                Step::Solved => {
                    equations.remove(at);
                    at = 0;
                }
                Step::Split(more) => {
                    equations.remove(at);
                    equations.extend(more);
                }
                Step::Never => return Ok(None),
            }
        }
        Ok(Some(equations))
    }

    /// Whether two values are one, under what is solved. Two values
    /// conversion does not show one are not, here: a rule that does not
    /// fit leaves the equation, which a branch then states. Their levels
    /// are aside: an equation is at every level.
    pub fn same(&self, work: &mut Work<'_>, left: Value, right: Value) -> Result<bool, Wrong> {
        let mut converting = Converting::new(self.reader, Levels::Aside);
        let depth = self.world().depth(self.context);
        match converting.compare(work, depth, left, right, Comparison::Same) {
            Err(Wrong::Missing(_)) => Ok(false),
            answer => answer,
        }
    }

    fn step(&mut self, work: &mut Work<'_>, equation: Equation) -> Result<Step, Wrong> {
        if !self.same(work, equation.left_type, equation.right_type)? {
            return Ok(Step::Waits);
        }
        if self.same(work, equation.left, equation.right)? {
            return Ok(Step::Dropped);
        }
        let left = self.reader.weak_head(equation.left).driven(work)?;
        let right = self.reader.weak_head(equation.right).driven(work)?;
        let store = self.reader.store();
        let variable = |value: Value| match store.node(value) {
            Node::Waits {
                head: Head::Variable(level),
                spine,
            } if spine == crate::values::Spine::NONE => Some(level),
            _ => None,
        };
        // Of two variables the one bound later is solved first: a
        // variable is bound after those its type mentions.
        let sides = match (variable(left), variable(right)) {
            (Some(one), Some(other)) if other > one => vec![(other, left), (one, right)],
            (Some(one), Some(other)) => vec![(one, right), (other, left)],
            (Some(one), None) => vec![(one, right)],
            (None, Some(other)) => vec![(other, left)],
            (None, None) => Vec::new(),
        };
        if !sides.is_empty() {
            for (level, value) in sides {
                let mut seen = Vec::new();
                match self.occurs(work, level, value, true, &mut seen)? {
                    Occurs::No => {
                        self.reader.refinements =
                            store.refine(self.reader.refinements, level, value);
                        return Ok(Step::Solved);
                    }
                    Occurs::UnderConstructors => return Ok(Step::Never),
                    Occurs::Somewhere => {}
                }
            }
            return Ok(Step::Waits);
        }
        match (
            self.reader.rigid_parts(left),
            self.reader.rigid_parts(right),
        ) {
            (
                Some((one, instance, one_arguments)),
                Some((other, other_instance, other_arguments)),
            ) => {
                let (Some(one_former), Some(other_former)) =
                    (self.former_of(one), self.former_of(other))
                else {
                    return Ok(Step::Waits);
                };
                if one_former != other_former {
                    return Ok(Step::Waits);
                }
                if one != other {
                    return Ok(Step::Never);
                }
                let parameters = self.reader.parameters_of_constructor(one)? as usize;
                let declared = |instance| {
                    let declaration = self
                        .world()
                        .source(one.source)
                        .declaration(one.member)
                        .ok_or(Wrong::Malformed)?;
                    Ok::<_, Wrong>((one.source, instance, declaration.type_()))
                };
                let left_closure = self.declared_closure(work, declared(instance)?)?;
                let right_closure = self.declared_closure(work, declared(other_instance)?)?;
                let (Some(left_closure), Some(right_closure)) = (left_closure, right_closure)
                else {
                    return Ok(Step::Split(Vec::new()));
                };
                Ok(Step::Split(self.pairs(
                    work,
                    (left_closure, right_closure),
                    parameters,
                    &one_arguments,
                    &other_arguments,
                )?))
            }
            _ => match (store.node(left), store.node(right)) {
                (Node::Tuple(one), Node::Tuple(other)) => {
                    let Node::TupleType(closure) =
                        store.node(self.reader.weak_head(equation.left_type).driven(work)?)
                    else {
                        return Ok(Step::Waits);
                    };
                    let one = store.list(one).to_vec();
                    let other = store.list(other).to_vec();
                    Ok(Step::Split(self.pairs(
                        work,
                        (closure, closure),
                        0,
                        &one,
                        &other,
                    )?))
                }
                _ => Ok(Step::Waits),
            },
        }
    }

    /// The former of a constructor; none for a member that is none.
    fn former_of(&self, global: Global) -> Option<luminus_terms::Member> {
        match self
            .world()
            .source(global.source)
            .declaration(global.member)
        {
            Some(Declaration::Constructor { former, .. }) => Some(former),
            _ => None,
        }
    }

    /// The closure of a declared type that is a function type; none for
    /// any other.
    fn declared_closure(
        &self,
        work: &mut Work<'_>,
        (source, instance, type_): (
            crate::values::Source,
            crate::values::Instance,
            luminus_terms::Term,
        ),
    ) -> Result<Option<Closure>, Wrong> {
        let value = self
            .reader
            .evaluate(source, instance, crate::values::Environment::EMPTY, type_)
            .driven(work)?;
        Ok(match self.reader.store().node(value) {
            Node::FunctionType { closure, .. } => Some(closure),
            _ => None,
        })
    }

    /// An equation for each pair of arguments past the first
    /// `parameters`, each at the type its binder has under the arguments
    /// before it, on its own side.
    fn pairs(
        &self,
        work: &mut Work<'_>,
        (left_closure, right_closure): (Closure, Closure),
        parameters: usize,
        one: &[Value],
        other: &[Value],
    ) -> Result<Vec<Equation>, Wrong> {
        if one.len() != other.len() || one.len() > self.reader.binders(left_closure) {
            return Err(Wrong::Malformed);
        }
        let mut equations = Vec::with_capacity(one.len().saturating_sub(parameters));
        for position in parameters..one.len() {
            equations.push(Equation {
                left: one[position],
                right: other[position],
                left_type: self
                    .reader
                    .binder_type(left_closure, &one[..position])
                    .driven(work)?,
                right_type: self
                    .reader
                    .binder_type(right_closure, &other[..position])
                    .driven(work)?,
            });
        }
        Ok(equations)
    }

    /// Where the variable at `level` stands in `value`, read at its weak
    /// heads: a variable bound after it that the value mentions is read
    /// in its type too, once (`seen`). `constructors` says that only
    /// constructors stand above.
    fn occurs(
        &self,
        work: &mut Work<'_>,
        level: u32,
        value: Value,
        constructors: bool,
        seen: &mut Vec<u32>,
    ) -> Result<Occurs, Wrong> {
        work.nested(|work| self.occurs_in(work, level, value, constructors, seen))
    }

    fn occurs_in(
        &self,
        work: &mut Work<'_>,
        level: u32,
        value: Value,
        constructors: bool,
        seen: &mut Vec<u32>,
    ) -> Result<Occurs, Wrong> {
        work.step()?;
        let store = self.reader.store();
        let value = self.reader.weak_head(value).driven(work)?;
        let mut found = Occurs::No;
        match store.node(value) {
            Node::Sort { .. } => {}
            Node::FunctionType { closure, .. }
            | Node::Function { closure, .. }
            | Node::TupleType(closure) => {
                found = found.max(self.occurs_in_closure(work, level, closure, seen)?);
            }
            Node::Tuple(fields) => {
                for field in store.list(fields).to_vec() {
                    found = found.max(self.occurs(work, level, field, constructors, seen)?);
                }
            }
            Node::Rigid {
                global, arguments, ..
            } => {
                let under = constructors && self.former_of(global).is_some();
                for argument in store.list(arguments).to_vec() {
                    found = found.max(self.occurs(work, level, argument, under, seen)?);
                }
            }
            Node::Proof { proposition } => {
                found = found.max(self.occurs(work, level, proposition, false, seen)?);
            }
            Node::Ap {
                family,
                left,
                right,
            } => {
                for part in [family, left, right] {
                    found = found.max(self.occurs(work, level, part, false, seen)?);
                }
            }
            // A function no term writes stands only in the rows a type
            // computes to, which are read where they are applied.
            Node::Family(_) => found = Occurs::Somewhere,
            Node::Natural { .. } => {}
            Node::Offset { rest, .. } => {
                found = found.max(self.occurs(work, level, rest, constructors, seen)?);
            }
            Node::Word { type_, .. } => {
                found = found.max(self.occurs(work, level, type_, false, seen)?);
            }
            Node::Allocated { call, .. } => {
                found = found.max(self.occurs(work, level, call, false, seen)?);
            }
            Node::Waits { head, spine } => {
                let eliminations = store.eliminations(spine);
                if let Head::Variable(other) = head {
                    if other == level {
                        return Ok(if constructors && eliminations.is_empty() {
                            Occurs::UnderConstructors
                        } else {
                            Occurs::Somewhere
                        });
                    }
                    if other > level && !seen.contains(&other) {
                        seen.push(other);
                        let depth = self.world().depth(self.context);
                        let index = depth.checked_sub(other + 1).ok_or(Wrong::Malformed)?;
                        let type_ = self
                            .world()
                            .type_of(self.context, index)
                            .ok_or(Wrong::Malformed)?;
                        if self.occurs(work, level, type_, false, seen)? != Occurs::No {
                            found = Occurs::Somewhere;
                        }
                    }
                }
                if let Head::Join(statement) = head {
                    found = found.max(self.occurs_in_statement(work, level, statement, seen)?);
                }
                if let Head::Cast(cast) = head {
                    for part in [cast.from, cast.to, cast.value] {
                        found = found.max(self.occurs(work, level, part, false, seen)?);
                    }
                }
                for elimination in eliminations {
                    let met = match elimination {
                        Elimination::Apply(arguments) => {
                            let mut met = Occurs::No;
                            for argument in store.list(arguments).to_vec() {
                                met = met.max(self.occurs(work, level, argument, false, seen)?);
                            }
                            met
                        }
                        Elimination::Project(_) | Elimination::Field { .. } => Occurs::No,
                        Elimination::Match(closure) => {
                            self.occurs_in_closure(work, level, closure, seen)?
                        }
                        Elimination::Take(statement) => {
                            self.occurs_in_statement(work, level, statement, seen)?
                        }
                    };
                    found = found.max(met);
                }
            }
        }
        // A variable under something that computes is no part of it.
        Ok(match found {
            Occurs::UnderConstructors if !constructors => Occurs::Somewhere,
            found => found,
        })
    }

    /// Where the variable stands in what a statement of a sequence can
    /// see of its environment: the sequence's scope and the names before
    /// it.
    fn occurs_in_statement(
        &self,
        work: &mut Work<'_>,
        level: u32,
        statement: Statement,
        seen: &mut Vec<u32>,
    ) -> Result<Occurs, Wrong> {
        let store = self.reader.store();
        let statement = store.statement_closure(statement);
        let closure = statement.closure;
        let range = self.world().source(closure.source).free_range(closure.term) + statement.before;
        let mut found = Occurs::No;
        for index in 0..range {
            let value = store
                .lookup(closure.environment, index)
                .ok_or(Wrong::Malformed)?;
            if self.occurs(work, level, value, false, seen)? != Occurs::No {
                found = Occurs::Somewhere;
            }
        }
        Ok(found)
    }

    /// Where the variable stands in what a closure's term names of its
    /// environment.
    fn occurs_in_closure(
        &self,
        work: &mut Work<'_>,
        level: u32,
        closure: Closure,
        seen: &mut Vec<u32>,
    ) -> Result<Occurs, Wrong> {
        let store = self.reader.store();
        let block = self.world().source(closure.source);
        let range = block.free_range(closure.term);
        // Only the variables the term names: one bound after them is in
        // its range and no part of it.
        let named = crate::computation::parameters_named(block, closure.term, range);
        let mut found = Occurs::No;
        for index in (0..range).filter(|index| named[(range - index - 1) as usize]) {
            let value = store
                .lookup(closure.environment, index)
                .ok_or(Wrong::Malformed)?;
            if self.occurs(work, level, value, false, seen)? != Occurs::No {
                found = Occurs::Somewhere;
            }
        }
        Ok(found)
    }
}

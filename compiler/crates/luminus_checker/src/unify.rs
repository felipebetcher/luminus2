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
//! Each function that may read an answer waits in place for it
//! (`#[waits]`). The equations in work are a list of the run that only
//! grows: a step that splits one pushes the new equations after the
//! others, and one dropped is marked, so the order is that of a list
//! whose equations are removed.
//!
//! Time: each step one comparison, or one walk of the side a variable is
//! solved as and of the types of the variables bound after it that it
//! meets; a solution starts the list again, so O(solutions × equations)
//! steps. Space: the equations.

use luminus_rules::{Values, waits};
use luminus_terms::{Declaration, Read as _};

use crate::World;
use crate::convert::Comparison;
use crate::evaluate::Reader;
use crate::values::{Closure, Elimination, Global, Head, Node, Refinements, Statement, Value};
use crate::waiting::step;
use crate::world::{Context, Wrong};

/// Two values a branch takes to be one, each with its type.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Equation {
    pub left: Value,
    pub right: Value,
    pub left_type: Value,
    pub right_type: Value,
}

/// What one rule does with one equation.
#[derive(Clone, Copy)]
enum Step {
    /// No rule fits it now.
    Waits,
    Dropped,
    /// Dropped, with a variable solved as these refinements say: an
    /// equation that waited may fit a rule now.
    Solved(Refinements),
    /// Replaced by the equations pushed after the others.
    Split,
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
#[derive(Clone, Copy)]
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

    fn world(self) -> &'w World<'b> {
        self.reader.world
    }

    /// What is solved so far.
    pub fn refinements(self) -> Refinements {
        self.reader.refinements
    }

    /// The unification that solved `equations`, where they have a unifier,
    /// with the equations no rule fits; none where they have none.
    #[waits]
    pub fn unified<'a>(
        self,
        equations: &'a [Equation],
    ) -> Result<Option<(Unifying<'w, 'b>, Vec<Equation>)>, Wrong> {
        let given = Values::of(run, equations);
        let left = Values::new(run);
        let unified = self.unify(given, left).await?;
        Ok(unified.map(|unifying| (unifying, left.read(&run).to_vec())))
    }

    /// The unification that solved `equations`, where they have a
    /// unifier, the equations no rule fits pushed to `left`; none where
    /// they have none.
    #[waits]
    pub fn unify(
        self,
        equations: Values<Equation>,
        left: Values<Equation>,
    ) -> Result<Option<Unifying<'w, 'b>>, Wrong> {
        let all = Values::of(run, equations.read(&run));
        // The indices of the equations dropped.
        let dropped: Values<usize> = Values::new(run);
        let mut unifying = self;
        let mut at = 0;
        while at < all.len(run) {
            if dropped.read(&run).contains(&at) {
                at += 1;
                continue;
            }
            step(run)?;
            match unifying.step(all.get(run, at), all).await? {
                Step::Waits => at += 1,
                Step::Dropped | Step::Split => {
                    dropped.push(run, at);
                    at += 1;
                }
                Step::Solved(refinements) => {
                    unifying.reader.refinements = refinements;
                    dropped.push(run, at);
                    at = 0;
                }
                Step::Never => return Ok(None),
            }
        }
        for index in 0..all.len(run) {
            if !dropped.read(&run).contains(&index) {
                left.push(run, all.get(run, index));
            }
        }
        Ok(Some(unifying))
    }

    /// Whether two values are one, under what is solved. Two values
    /// conversion does not show one are not, here: a rule that does not
    /// fit leaves the equation, which a branch then states. Their levels
    /// are aside: an equation is at every level.
    #[waits]
    pub fn same(self, left: Value, right: Value) -> Result<bool, Wrong> {
        let depth = self.world().depth(self.context);
        match self
            .reader
            .compare(depth, left, right, Comparison::Same)
            .await
        {
            Err(Wrong::Missing(_)) => Ok(false),
            answer => answer,
        }
    }

    /// What one rule does with `equation`; equations it is split into
    /// are pushed to `more`.
    #[waits]
    fn step(self, equation: Equation, more: Values<Equation>) -> Result<Step, Wrong> {
        if !self.same(equation.left_type, equation.right_type).await? {
            return Ok(Step::Waits);
        }
        if self.same(equation.left, equation.right).await? {
            return Ok(Step::Dropped);
        }
        let left = self.reader.weak_head(equation.left).await?;
        let right = self.reader.weak_head(equation.right).await?;
        let store = self.reader.store();
        let variable = move |value: Value| match store.node(value) {
            Node::Waits {
                head: Head::Variable(level),
                spine,
            } if spine == crate::values::Spine::NONE => Some(level),
            _ => None,
        };
        // Of two variables the one bound later is solved first: a
        // variable is bound after those its type mentions.
        let sides: Values<(u32, Value)> = Values::new(run);
        match (variable(left), variable(right)) {
            (Some(one), Some(other)) if other > one => {
                sides.push(run, (other, left));
                sides.push(run, (one, right));
            }
            (Some(one), Some(other)) => {
                sides.push(run, (one, right));
                sides.push(run, (other, left));
            }
            (Some(one), None) => sides.push(run, (one, right)),
            (None, Some(other)) => sides.push(run, (other, left)),
            (None, None) => {}
        }
        if !sides.is_empty(run) {
            for (level, value) in sides {
                let seen = Values::new(run);
                match self.occurs(level, value, true, seen).await? {
                    Occurs::No => {
                        return Ok(Step::Solved(store.refine(
                            self.reader.refinements,
                            level,
                            value,
                        )));
                    }
                    Occurs::UnderConstructors => return Ok(Step::Never),
                    Occurs::Somewhere => {}
                }
            }
            return Ok(Step::Waits);
        }
        let rigid = move |value: Value| {
            self.reader
                .rigid_parts(value)
                .map(|(global, instance, arguments)| {
                    (global, instance, Values::of(run, &arguments))
                })
        };
        match (rigid(left), rigid(right)) {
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
                let declared = self
                    .world()
                    .source(one.source)
                    .declaration(one.member)
                    .ok_or(Wrong::Malformed)?
                    .type_();
                let left_closure = self
                    .declared_closure((one.source, instance, declared))
                    .await?;
                let right_closure = self
                    .declared_closure((one.source, other_instance, declared))
                    .await?;
                let (Some(left_closure), Some(right_closure)) = (left_closure, right_closure)
                else {
                    return Ok(Step::Split);
                };
                self.pairs(
                    (left_closure, right_closure),
                    parameters,
                    (one_arguments, other_arguments),
                    more,
                )
                .await?;
                Ok(Step::Split)
            }
            _ => match (store.node(left), store.node(right)) {
                (Node::Tuple(one), Node::Tuple(other)) => {
                    let Node::TupleType(closure) =
                        store.node(self.reader.weak_head(equation.left_type).await?)
                    else {
                        return Ok(Step::Waits);
                    };
                    let one = Values::of(run, store.list(one));
                    let other = Values::of(run, store.list(other));
                    self.pairs((closure, closure), 0, (one, other), more)
                        .await?;
                    Ok(Step::Split)
                }
                _ => Ok(Step::Waits),
            },
        }
    }

    /// The former of a constructor; none for a member that is none.
    fn former_of(self, global: Global) -> Option<luminus_terms::Member> {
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
    #[waits]
    fn declared_closure(
        self,
        (source, instance, type_): (
            crate::values::Source,
            crate::values::Instance,
            luminus_terms::Term,
        ),
    ) -> Result<Option<Closure>, Wrong> {
        let value = self
            .reader
            .evaluate(source, instance, crate::values::Environment::EMPTY, type_)
            .await?;
        Ok(match self.reader.store().node(value) {
            Node::FunctionType { closure, .. } => Some(closure),
            _ => None,
        })
    }

    /// An equation for each pair of arguments past the first
    /// `parameters`, each at the type its binder has under the arguments
    /// before it, on its own side, pushed to `equations`.
    #[waits]
    fn pairs(
        self,
        (left_closure, right_closure): (Closure, Closure),
        parameters: usize,
        (one, other): (Values<Value>, Values<Value>),
        equations: Values<Equation>,
    ) -> Result<(), Wrong> {
        if one.len(run) != other.len(run) || one.len(run) > self.reader.binders(left_closure) {
            return Err(Wrong::Malformed);
        }
        for position in parameters..one.len(run) {
            let before = Values::of(run, &one.read(&run)[..position]);
            let left_type = self.reader.binder_type(left_closure, before).await?;
            let before = Values::of(run, &other.read(&run)[..position]);
            let right_type = self.reader.binder_type(right_closure, before).await?;
            equations.push(
                run,
                Equation {
                    left: one.get(run, position),
                    right: other.get(run, position),
                    left_type,
                    right_type,
                },
            );
        }
        Ok(())
    }

    /// Where the variable at `level` stands in `value`, read at its weak
    /// heads: a variable bound after it that the value mentions is read
    /// in its type too, once (`seen`). `constructors` says that only
    /// constructors stand above.
    #[waits]
    fn occurs(
        self,
        level: u32,
        value: Value,
        constructors: bool,
        seen: Values<u32>,
    ) -> Result<Occurs, Wrong> {
        step(run)?;
        let store = self.reader.store();
        let value = self.reader.weak_head(value).await?;
        let mut found = Occurs::No;
        match store.node(value) {
            Node::Sort { .. } => {}
            Node::FunctionType { closure, .. }
            | Node::Function { closure, .. }
            | Node::TupleType(closure) => {
                found = found.max(self.occurs_in_closure(level, closure, seen).await?);
            }
            Node::Tuple(fields) => {
                for field in store.list(fields) {
                    found = found.max(self.occurs(level, *field, constructors, seen).await?);
                }
            }
            Node::Rigid {
                global, arguments, ..
            } => {
                let under = constructors && self.former_of(global).is_some();
                for argument in store.list(arguments) {
                    found = found.max(self.occurs(level, *argument, under, seen).await?);
                }
            }
            Node::Proof { proposition } => {
                found = found.max(self.occurs(level, proposition, false, seen).await?);
            }
            Node::Ap {
                family,
                left,
                right,
            } => {
                for index in 0..3 {
                    let part = [family, left, right][index];
                    found = found.max(self.occurs(level, part, false, seen).await?);
                }
            }
            // A function no term writes stands only in the rows a type
            // computes to, which are read where they are applied.
            Node::Family(_) => found = Occurs::Somewhere,
            Node::Natural { .. } => {}
            Node::Offset { rest, .. } => {
                found = found.max(self.occurs(level, rest, constructors, seen).await?);
            }
            Node::Word { type_, .. } => {
                found = found.max(self.occurs(level, type_, false, seen).await?);
            }
            Node::Allocated { call, .. } => {
                found = found.max(self.occurs(level, call, false, seen).await?);
            }
            Node::Waits { head, spine } => {
                let eliminations = Values::of(run, &store.eliminations(spine));
                if let Head::Variable(other) = head {
                    if other == level {
                        return Ok(if constructors && eliminations.is_empty(run) {
                            Occurs::UnderConstructors
                        } else {
                            Occurs::Somewhere
                        });
                    }
                    if other > level && !seen.read(&run).contains(&other) {
                        seen.push(run, other);
                        let depth = self.world().depth(self.context);
                        let index = depth.checked_sub(other + 1).ok_or(Wrong::Malformed)?;
                        let type_ = self
                            .world()
                            .type_of(self.context, index)
                            .ok_or(Wrong::Malformed)?;
                        if self.occurs(level, type_, false, seen).await? != Occurs::No {
                            found = Occurs::Somewhere;
                        }
                    }
                }
                if let Head::Join(statement) = head {
                    found = found.max(self.occurs_in_statement(level, statement, seen).await?);
                }
                if let Head::Cast(cast) = head {
                    for index in 0..3 {
                        let part = [cast.from, cast.to, cast.value][index];
                        found = found.max(self.occurs(level, part, false, seen).await?);
                    }
                }
                for elimination in eliminations {
                    let met = match elimination {
                        Elimination::Apply(arguments) => {
                            let mut met = Occurs::No;
                            for argument in store.list(arguments) {
                                met = met.max(self.occurs(level, *argument, false, seen).await?);
                            }
                            met
                        }
                        Elimination::Project(_) | Elimination::Field { .. } => Occurs::No,
                        Elimination::Match(closure) => {
                            self.occurs_in_closure(level, closure, seen).await?
                        }
                        Elimination::Take(statement) => {
                            self.occurs_in_statement(level, statement, seen).await?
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
    #[waits]
    fn occurs_in_statement(
        self,
        level: u32,
        statement: Statement,
        seen: Values<u32>,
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
            if self.occurs(level, value, false, seen).await? != Occurs::No {
                found = Occurs::Somewhere;
            }
        }
        Ok(found)
    }

    /// Where the variable stands in what a closure's term names of its
    /// environment.
    #[waits]
    fn occurs_in_closure(
        self,
        level: u32,
        closure: Closure,
        seen: Values<u32>,
    ) -> Result<Occurs, Wrong> {
        let store = self.reader.store();
        let block = self.world().source(closure.source);
        let range = block.free_range(closure.term);
        // Only the variables the term names: one bound after them is in
        // its range and no part of it.
        let named = Values::of(
            run,
            &crate::computation::parameters_named(block, closure.term, range),
        );
        let mut found = Occurs::No;
        for index in 0..range {
            if !named.get(run, (range - index - 1) as usize) {
                continue;
            }
            let value = store
                .lookup(closure.environment, index)
                .ok_or(Wrong::Malformed)?;
            if self.occurs(level, value, false, seen).await? != Occurs::No {
                found = Occurs::Somewhere;
            }
        }
        Ok(found)
    }
}

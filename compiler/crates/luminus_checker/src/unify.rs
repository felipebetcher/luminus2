//! The unification of indices (`language/syntax.md`, `match`,
//! Unification): whether a constructor fits the type of a scrutinee, and
//! what its branch learns where it does.
//!
//! The equations are taken in order, each side read at its weak head
//! under what is solved so far. Each rule asks first that the two sides
//! have one type; then, in this order:
//!
//! - **Deletion.** The two sides convert: the equation is dropped (K).
//! - **SolutionNode.** One side is a variable the other does not mention,
//!   nor the type of a variable of it bound after: the variable is solved
//!   as the other side. Of two variables the one bound later is solved.
//!   A name a binding defines is no variable here: each side is read with
//!   such a name as its value (`Reader::weak_head_through_names`), so a
//!   scope that keeps the name beside its definition reads as one that
//!   holds the value.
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
//! (`#[waits]`). What one keeps across a wait is frozen in the region of
//! its run (`InRun`): the equations in work, the variables whose types
//! were read, the arguments of a constructor.
//!
//! Time: each step one comparison, or one walk of the side a variable is
//! solved as and of the types of the variables bound after it that it
//! meets; a solution starts the list again, so O(solutions × equations)
//! steps. Each step that changes the equations freezes them again:
//! O(equations) bytes of the region. Space: the equations.

use luminus_rules::{InRun, waits};
use luminus_terms::Declaration;

use crate::World;
use crate::convert::Comparison;
use crate::evaluate::Reader;
use crate::values::{
    Closure, Elimination, Global, Head, Node, Refinements, Statement, Value, WeakHead,
};
use crate::world::{Context, Wrong};

/// Two values a branch takes to be one, each with its type.
#[derive(Clone, Copy, Debug, luminus_rules::Identity)]
pub struct Equation {
    pub left: Value,
    pub right: Value,
    pub left_type: Value,
    pub right_type: Value,
}

/// What one rule does with one equation.
#[derive(Clone, Copy)]
enum Step<'w> {
    /// No rule fits it now.
    Waits,
    Dropped,
    /// Dropped, with a variable solved as these refinements say: an
    /// equation that waited may fit a rule now.
    Solved(Refinements),
    /// Replaced by these equations, after the others.
    Split(&'w [Equation]),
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

impl<'w> InRun<'w> for Unifying<'w, '_> {
    fn region(self) -> luminus_rules::Region<'w> {
        self.reader.region
    }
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

    /// The unification that solved `equations`, where they have a
    /// unifier, with the equations no rule fits; none where they have
    /// none.
    #[waits]
    pub fn unify(
        self,
        equations: &'w [Equation],
    ) -> Result<Option<(Unifying<'w, 'b>, &'w [Equation])>, Wrong> {
        let mut unifying = self;
        let mut equations = equations;
        let mut at = 0;
        while at < equations.len() {
            match unifying.step(equations[at]).await? {
                Step::Waits => at += 1,
                Step::Dropped => equations = self.without(equations, at),
                Step::Solved(refinements) => {
                    unifying.reader.refinements = refinements;
                    equations = self.without(equations, at);
                    at = 0;
                }
                Step::Split(more) => {
                    let mut split = equations.to_vec();
                    split.remove(at);
                    split.extend_from_slice(more);
                    equations = self.freeze(&split);
                }
                Step::Never => return Ok(None),
            }
        }
        Ok(Some((unifying, equations)))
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

    /// What one rule does with `equation`.
    #[waits]
    fn step(self, equation: Equation) -> Result<Step<'w>, Wrong> {
        if !self.same(equation.left_type, equation.right_type).await? {
            return Ok(Step::Waits);
        }
        if self.same(equation.left, equation.right).await? {
            return Ok(Step::Dropped);
        }
        let left = self.reader.weak_head_through_names(equation.left).await?;
        let right = self.reader.weak_head_through_names(equation.right).await?;
        let store = self.reader.store();
        let variable = |value: WeakHead| match store.node(value) {
            Node::Waits {
                head: Head::Variable(level),
                spine,
            } if spine == crate::values::Spine::NONE => Some(level),
            _ => None,
        };
        // Of two variables the one bound later is solved first: a
        // variable is bound after those its type mentions.
        let sides = self.freeze(&match (variable(left), variable(right)) {
            (Some(one), Some(other)) if other > one => vec![(other, left), (one, right)],
            (Some(one), Some(other)) => vec![(one, right), (other, left)],
            (Some(one), None) => vec![(one, right)],
            (None, Some(other)) => vec![(other, left)],
            (None, None) => Vec::new(),
        });
        if !sides.is_empty() {
            for &(level, value) in sides {
                match self.occurs(level, value.value(), true, &[]).await?.0 {
                    Occurs::No => {
                        return Ok(Step::Solved(store.refine(
                            self.reader.refinements,
                            level,
                            value.value(),
                        )));
                    }
                    Occurs::UnderConstructors => return Ok(Step::Never),
                    Occurs::Somewhere => {}
                }
            }
            return Ok(Step::Waits);
        }
        let rigid = |value: WeakHead| {
            self.reader
                .rigid_parts(value)
                .map(|(global, instance, arguments)| (global, instance, self.freeze(&arguments)))
        };
        match (rigid(left), rigid(right)) {
            (
                Some((one, instance, one_arguments)),
                Some((other, other_instance, other_arguments)),
            ) => {
                let (Some(one_former), Some(other_former)) =
                    (self.former_of(one).await?, self.former_of(other).await?)
                else {
                    return Ok(Step::Waits);
                };
                if one_former != other_former {
                    return Ok(Step::Waits);
                }
                if one != other {
                    return Ok(Step::Never);
                }
                let parameters = self.reader.parameters_of_constructor(one).await? as usize;
                let (declared, declared_in) = self
                    .reader
                    .declaration_whole(one)
                    .await?
                    .ok_or(Wrong::Malformed)?;
                let declared = declared.type_();
                let left_closure = self
                    .declared_closure((declared_in, instance, declared))
                    .await?;
                let right_closure = self
                    .declared_closure((declared_in, other_instance, declared))
                    .await?;
                let (Some(left_closure), Some(right_closure)) = (left_closure, right_closure)
                else {
                    return Ok(Step::Split(&[]));
                };
                Ok(Step::Split(
                    self.pairs(
                        (left_closure, right_closure),
                        parameters,
                        (one_arguments, other_arguments),
                    )
                    .await?,
                ))
            }
            _ => match (store.node(left), store.node(right)) {
                (Node::Tuple(one), Node::Tuple(other)) => {
                    let Node::TupleType(closure) =
                        store.node(self.reader.weak_head(equation.left_type).await?)
                    else {
                        return Ok(Step::Waits);
                    };
                    Ok(Step::Split(
                        self.pairs((closure, closure), 0, (store.list(one), store.list(other)))
                            .await?,
                    ))
                }
                _ => Ok(Step::Waits),
            },
        }
    }

    /// The former of a constructor; none for a member that is none.
    #[waits]
    fn former_of(self, global: Global) -> Result<Option<luminus_terms::Member>, Wrong> {
        Ok(match self.reader.declaration_whole(global).await? {
            Some((Declaration::Constructor { former, .. }, _)) => Some(former),
            _ => None,
        })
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
        let value = self.reader.weak_head(value).await?;
        Ok(match self.reader.store().node(value) {
            Node::FunctionType { closure, .. } => Some(closure),
            _ => None,
        })
    }

    /// An equation for each pair of arguments past the first
    /// `parameters`, each at the type its binder has under the arguments
    /// before it, on its own side.
    #[waits]
    fn pairs(
        self,
        (left_closure, right_closure): (Closure, Closure),
        parameters: usize,
        (one, other): (&'w [Value], &'w [Value]),
    ) -> Result<&'w [Equation], Wrong> {
        if one.len() != other.len() || one.len() > self.reader.binders(left_closure) {
            return Err(Wrong::Malformed);
        }
        let mut equations: &'w [Equation] = &[];
        for position in parameters..one.len() {
            let equation = Equation {
                left: one[position],
                right: other[position],
                left_type: self
                    .reader
                    .binder_type(left_closure, &one[..position])
                    .await?,
                right_type: self
                    .reader
                    .binder_type(right_closure, &other[..position])
                    .await?,
            };
            equations = self.with(equations, equation);
        }
        Ok(equations)
    }

    /// Where the variable at `level` stands in `value`, read at its weak
    /// heads, and the variables whose types were read: a variable bound
    /// after it that the value mentions is read in its type too, once
    /// (`seen`, those read before). `constructors` says that only
    /// constructors stand above.
    #[waits]
    fn occurs(
        self,
        level: u32,
        value: Value,
        constructors: bool,
        seen: &'w [u32],
    ) -> Result<(Occurs, &'w [u32]), Wrong> {
        let store = self.reader.store();
        let value = self.reader.weak_head_through_names(value).await?;
        let mut seen = seen;
        let mut found = Occurs::No;
        match store.node(value) {
            Node::Sort { .. } => {}
            Node::FunctionType { closure, .. }
            | Node::Function { closure, .. }
            | Node::TupleType(closure) => {
                let met;
                (met, seen) = self.occurs_in_closure(level, closure, seen).await?;
                found = found.max(met);
            }
            Node::Tuple(fields) => {
                for &field in store.list(fields) {
                    let met;
                    (met, seen) = self.occurs(level, field, constructors, seen).await?;
                    found = found.max(met);
                }
            }
            Node::Rigid {
                global, arguments, ..
            } => {
                let under = constructors && self.former_of(global).await?.is_some();
                for &argument in store.list(arguments) {
                    let met;
                    (met, seen) = self.occurs(level, argument, under, seen).await?;
                    found = found.max(met);
                }
            }
            Node::Proof { proposition } => {
                let met;
                (met, seen) = self.occurs(level, proposition, false, seen).await?;
                found = found.max(met);
            }
            Node::Ap {
                family,
                left,
                right,
            } => {
                for part in [family, left, right] {
                    let met;
                    (met, seen) = self.occurs(level, part, false, seen).await?;
                    found = found.max(met);
                }
            }
            // A function no term writes stands only in the rows a type
            // computes to, which are read where they are applied.
            Node::Family(_) => found = Occurs::Somewhere,
            Node::Natural { .. } => {}
            Node::Offset { rest, .. } => {
                let met;
                (met, seen) = self.occurs(level, rest, constructors, seen).await?;
                found = found.max(met);
            }
            Node::Word { type_, .. } => {
                let met;
                (met, seen) = self.occurs(level, type_, false, seen).await?;
                found = found.max(met);
            }
            Node::Allocated { call, .. } => {
                let met;
                (met, seen) = self.occurs(level, call, false, seen).await?;
                found = found.max(met);
            }
            Node::Waits { head, spine } => {
                let eliminations = self.freeze(&store.eliminations(spine));
                if let Head::Variable(other) = head {
                    if other == level {
                        let at = if constructors && eliminations.is_empty() {
                            Occurs::UnderConstructors
                        } else {
                            Occurs::Somewhere
                        };
                        return Ok((at, seen));
                    }
                    if other > level && !seen.contains(&other) {
                        seen = self.with(seen, other);
                        let depth = self.world().depth(self.context);
                        let index = depth.checked_sub(other + 1).ok_or(Wrong::Malformed)?;
                        let type_ = self
                            .world()
                            .type_of(self.context, index)
                            .ok_or(Wrong::Malformed)?;
                        let met;
                        (met, seen) = self.occurs(level, type_, false, seen).await?;
                        if met != Occurs::No {
                            found = Occurs::Somewhere;
                        }
                    }
                }
                if let Head::Join(statement) = head {
                    let met;
                    (met, seen) = self.occurs_in_statement(level, statement, seen).await?;
                    found = found.max(met);
                }
                if let Head::Cast(cast) = head {
                    for part in [cast.from, cast.to, cast.value] {
                        let met;
                        (met, seen) = self.occurs(level, part, false, seen).await?;
                        found = found.max(met);
                    }
                }
                for &elimination in eliminations {
                    let met = match elimination {
                        Elimination::Apply(arguments) => {
                            let mut met = Occurs::No;
                            for &argument in store.list(arguments) {
                                let at;
                                (at, seen) = self.occurs(level, argument, false, seen).await?;
                                met = met.max(at);
                            }
                            met
                        }
                        Elimination::Project(_) | Elimination::Field { .. } => Occurs::No,
                        Elimination::Match(closure) => {
                            let met;
                            (met, seen) = self.occurs_in_closure(level, closure, seen).await?;
                            met
                        }
                        Elimination::Take(statement) => {
                            let met;
                            (met, seen) = self.occurs_in_statement(level, statement, seen).await?;
                            met
                        }
                    };
                    found = found.max(met);
                }
            }
        }
        // A variable under something that computes is no part of it.
        let found = match found {
            Occurs::UnderConstructors if !constructors => Occurs::Somewhere,
            found => found,
        };
        Ok((found, seen))
    }

    /// Where the variable stands in what a statement of a sequence can
    /// see of its environment: the sequence's scope and the names before
    /// it; and the variables whose types were read.
    #[waits]
    fn occurs_in_statement(
        self,
        level: u32,
        statement: Statement,
        seen: &'w [u32],
    ) -> Result<(Occurs, &'w [u32]), Wrong> {
        let store = self.reader.store();
        let statement = store.statement_closure(statement);
        let closure = statement.closure;
        let range = self.world().source(closure.source).free_range(closure.term) + statement.before;
        let mut seen = seen;
        let mut found = Occurs::No;
        for index in 0..range {
            let value = store
                .lookup(closure.environment, index)
                .ok_or(Wrong::Malformed)?;
            let met;
            (met, seen) = self.occurs(level, value, false, seen).await?;
            if met != Occurs::No {
                found = Occurs::Somewhere;
            }
        }
        Ok((found, seen))
    }

    /// Where the variable stands in what a closure's term names of its
    /// environment; and the variables whose types were read.
    #[waits]
    fn occurs_in_closure(
        self,
        level: u32,
        closure: Closure,
        seen: &'w [u32],
    ) -> Result<(Occurs, &'w [u32]), Wrong> {
        let store = self.reader.store();
        let block = self.world().source(closure.source);
        let range = block.free_range(closure.term);
        // Only the variables the term names: one bound after them is in
        // its range and no part of it.
        let named = self.freeze(&crate::computation::parameters_named(
            block,
            closure.term,
            range,
        ));
        let mut seen = seen;
        let mut found = Occurs::No;
        for index in 0..range {
            if !named[(range - index - 1) as usize] {
                continue;
            }
            let value = store
                .lookup(closure.environment, index)
                .ok_or(Wrong::Malformed)?;
            let met;
            (met, seen) = self.occurs(level, value, false, seen).await?;
            if met != Occurs::No {
                found = Occurs::Somewhere;
            }
        }
        Ok((found, seen))
    }
}

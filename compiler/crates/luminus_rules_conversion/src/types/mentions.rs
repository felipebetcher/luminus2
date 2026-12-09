//! Whether a value mentions something: a variable, or a member of a block.
//!
//! The unification of indices asks it before it defines a variable
//! (`unify.rs`), positivity asks it of a part where a type being defined
//! may not stand (`positive.rs`), and a checker asks it of what it
//! would solve an unknown with.
//!
//! A value is walked as it stands, with what is suspended computed and
//! nothing opened but a binding, whose value is walked in its place. A
//! function, a function type, a tuple type, a `match` that waits and a
//! sequence that waits hold a term and an environment: the term is read
//! as written, and each variable it reads of the environment is walked
//! as a value. So nothing is evaluated under a binder, and what is found
//! is what is written: a mention that computing would remove still
//! counts. Agda's occurs check reads the term the same way, and
//! normalizes only where it fails (`TypeChecking/Rules/LHS/Unify.hs`,
//! `solutionStep`).
//!
//! A variable with no value, bound after a given one, is walked through
//! its type too where the walk is asked to: defining `x` as a term whose
//! variable `y` has `x` in its type would leave no order for the two
//! (Agda, `TypeChecking/Telescope.hs`, `instantiateTelescope`).
//!
//! Time and space: O(1) for each value, each term and environment, and
//! each variable met, once each.

use crate::rules_only::TelescopeForRules;
use crate::rules_only::ValuesOfForRules;
use luminus_terms::Read as _;
use luminus_terms::Unknown;
use luminus_terms::{Form, Inside, Term};
use luminus_values::value::ValueForm;

use crate::layer::Converting;
use crate::value::Mention;
use crate::value::RigidNode;
use crate::value::{
    Addressed, Arguments, ClosureNode, Elimination, Environment, Global, Head, Instance, ListItems,
    LiteralNode, Local, Value,
};
use luminus_rules_block_in_work::layer::Nesting;
use luminus_rules_block_in_work::run::Rule;
use luminus_rules_block_in_work::run::Wrong;
use luminus_structures::Set;

/// What a walk met that it may be looking for.
#[derive(Clone, Copy, Debug)]
pub enum Met {
    Local(Local),
    Global(Global),
    /// An unknown with no solution: the walk goes on past it, and the
    /// value waits on it.
    Unknown(Unknown),
}

/// How a value mentions what is looked for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mentions {
    No,
    /// Somewhere that computing may remove: under a call, in a type, in
    /// the type of a variable.
    Somewhere,
    /// It waits on an unknown, whose solution may mention it.
    Waits(Unknown),
    /// Under constructors and tuples only.
    UnderConstructors,
}

impl Mentions {
    fn and(self, other: Self) -> Self {
        let rank = |mentions: Self| match mentions {
            Self::No => 0,
            Self::Somewhere => 1,
            Self::Waits(_) => 2,
            Self::UnderConstructors => 3,
        };
        if rank(other) > rank(self) {
            other
        } else {
            self
        }
    }
}

/// One walk: what was visited, and what is asked of it.
pub struct Walk<'a> {
    sought: &'a mut dyn FnMut(Met) -> bool,
    /// The variables with no value made after this many were are walked
    /// through their types too.
    types_after: Option<crate::value::LocalsMade>,
    /// Whether the parameters of a constructor are passed over: they
    /// are the arguments of its type, which a value does not hold.
    values_only: bool,
    /// The locals with a value not walked through: each is itself, and
    /// what its value names is not named.
    opaque: &'a [Local],
    // tidy(table): no answer: the values one walk visited, so each is visited once
    values: Set<(Value, bool)>,
    // tidy(table): no answer: the terms one walk visited, so each is visited once
    terms: Set<(Instance, Term, Environment, Inside)>,
}

impl<'a> Walk<'a> {
    pub fn new(sought: &'a mut dyn FnMut(Met) -> bool) -> Self {
        Self {
            sought,
            types_after: None,
            values_only: false,
            opaque: &[],
            values: Set::default(),
            terms: Set::default(),
        }
    }

    /// Walks through the type of each variable with no value that was
    /// made after `local`.
    pub(crate) fn through_types_after(mut self, local: Local) -> Self {
        self.types_after = Some(local.after());
        self
    }
}

impl Walk<'_> {
    /// Walks through the type of every variable with no value.
    pub fn through_every_type(mut self) -> Self {
        self.types_after = Some(crate::value::LocalsMade::NONE);
        self
    }

    /// Passes over the parameters of each constructor.
    pub fn values_only(mut self) -> Self {
        self.values_only = true;
        self
    }
}

impl<'s> Converting<'_, 's> {
    /// Whether a value names any of `locals`, walking through the value
    /// of a local with one but those of `opaque`: what a term written
    /// with the locals of `opaque` as variables and every other local
    /// with a value as that value mentions. A value that also waits on
    /// an unknown names what it was met naming: the walk goes on past
    /// the unknown, and what it met is the answer.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn names_any_through(
        &mut self,
        value: Value,
        locals: &[Local],
        opaque: &[Local],
    ) -> Result<bool, Wrong> {
        if locals.is_empty() {
            return Ok(false);
        }
        let mut named = false;
        let mut sought = |found: Met| {
            let sought = matches!(found, Met::Local(met) if locals.contains(&met));
            named |= sought;
            sought
        };
        let mut walk = Walk::new(&mut sought);
        walk.opaque = opaque;
        self.mentions(&mut walk, value, false)?;
        Ok(named)
    }

    /// Each local a value names, walking through the value of a local
    /// with one but those of `opaque`, as `names_any_through` does: `met`
    /// is told each local the walk meets, a local with a value before
    /// its value. Those `names_any_through` finds for any list are those
    /// told here, in one walk of the value where asking each local alone
    /// walks it once for each. O(the value), as `mentions`.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn locals_named_through(
        &mut self,
        value: Value,
        opaque: &[Local],
        met: &mut dyn FnMut(Local),
    ) -> Result<(), Wrong> {
        let mut sought = |found: Met| {
            if let Met::Local(local) = found {
                met(local);
            }
            false
        };
        let mut walk = Walk::new(&mut sought);
        walk.opaque = opaque;
        self.mentions(&mut walk, value, false)?;
        Ok(())
    }

    /// Whether a value names no variable and holds no unknown, as written:
    /// a closed value, which conversion alone compares. A definition
    /// stated to unfold only on closed arguments unfolds where they
    /// mention "no variable and no unknown" (`language/theory.md`,
    /// Conversion and equality): what is written, as a variable in a
    /// proof is, so an unknown of a proof counts (`unknown_left`).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn is_closed(&mut self, value: Value) -> Result<bool, Wrong> {
        if self.unknown_left(value)?.is_some() {
            return Ok(false);
        }
        let mut sought = |found: Met| matches!(found, Met::Local(_));
        let mut walk = Walk::new(&mut sought);
        Ok(self.mentions(&mut walk, value, false)? == Mentions::No)
    }

    /// Whether a value names, as written, a variable made since `mark`.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn names_local_made_since(
        &mut self,
        value: Value,
        mark: crate::value::LocalsMade,
    ) -> Result<bool, Wrong> {
        let mut sought = |found: Met| matches!(found, Met::Local(met) if met.made_since(mark));
        let mut walk = Walk::new(&mut sought);
        Ok(self.mentions(&mut walk, value, false)? != Mentions::No)
    }

    /// Whether a value names a variable, as written.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn names_local(&mut self, value: Value, local: Local) -> Result<bool, Wrong> {
        let mut sought = |found: Met| matches!(found, Met::Local(met) if met == local);
        let mut walk = Walk::new(&mut sought);
        Ok(self.mentions(&mut walk, value, false)? != Mentions::No)
    }

    /// The first unknown with no solution a value holds that a reading of
    /// the value reads, none of `besides`: what a comparison of it, a
    /// question of its shape or a choice made by it waits on. An unknown
    /// whose type has one value is not read: two values of such a type
    /// convert before either is opened (`language/theory.md`, Eta and
    /// Propositions; `one_value.rs`), and unification drops an equation
    /// at it (`language/syntax.md`, Unification), so whatever it is
    /// solved to changes no answer, as the proof of a premise a call left
    /// as a hole. A proposition is told by its sort, which no unknown in
    /// it changes; any other type by the walk of `OneValue`, whose answer
    /// is kept by the type, and which a type that waits on an unknown
    /// does not answer, so its unknown is read. The one reader of the
    /// unknowns a value waits on; `unknown_left` is the other question,
    /// what is left unfixed at all.
    ///
    /// Time: O(the value), and for each unknown it holds, besides
    /// `besides`, its class, and the walk of `OneValue` once for its type
    /// where it is no proposition.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn unknown_read(
        &mut self,
        value: Value,
        besides: &[Unknown],
    ) -> Result<Option<Unknown>, Wrong> {
        for unknown in self.unknowns_left(value)? {
            if besides.contains(&unknown) {
                continue;
            }
            match self.entry_type(unknown) {
                Some(type_) if self.is_proposition(type_)? || self.one_value_type(type_)? => {}
                _ => return Ok(Some(unknown)),
            }
        }
        Ok(None)
    }

    /// The first unknown with no solution a value holds, whatever its
    /// type, at any depth, as written: what is left unfixed in the value.
    /// It answers what is written, not what is read: whether a value is
    /// closed (`is_closed`), whether it may come to name a variable once
    /// what it holds is solved, and which unknown stands in a place the
    /// checker made for one. A question that waits on what a reading
    /// reads asks `unknown_read`. O(the value), as `mentions`.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn unknown_left(&mut self, value: Value) -> Result<Option<Unknown>, Wrong> {
        let mut sought = |_: Met| false;
        let mut walk = Walk::new(&mut sought);
        Ok(match self.mentions(&mut walk, value, false)? {
            Mentions::Waits(unknown) => Some(unknown),
            Mentions::No | Mentions::Somewhere | Mentions::UnderConstructors => None,
        })
    }

    /// Every unknown with no solution a value holds, whatever its type,
    /// at any depth, as written, each once in the order the walk meets
    /// them: through the solutions of those solved, which the walk reads
    /// in their place. The list `unknown_left` gives the first of, for a
    /// question of which unknowns stand in a value: whether it holds a
    /// given one, the order of unknowns by their types, the comparisons
    /// that join them, each left unfixed that a contradiction decides.
    /// O(the value), as `mentions`.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn unknowns_left(&mut self, value: Value) -> Result<Vec<Unknown>, Wrong> {
        let mut held = Vec::new();
        let mut sought = |found: Met| {
            if let Met::Unknown(met) = found
                && !held.contains(&met)
            {
                held.push(met);
            }
            false
        };
        let mut walk = Walk::new(&mut sought);
        self.mentions(&mut walk, value, false)?;
        Ok(held)
    }

    /// A variable: what is looked for, a binding walked as its value, or
    /// a variable bound late enough that its type is walked.
    fn mentions_local(
        &mut self,
        walk: &mut Walk<'_>,
        local: Local,
        under_constructors: bool,
    ) -> Result<Mentions, Wrong> {
        if (walk.sought)(Met::Local(local)) {
            return Ok(if under_constructors {
                Mentions::UnderConstructors
            } else {
                Mentions::Somewhere
            });
        }
        let node = self.machine.region()[local];
        match node.value() {
            Some(_) if walk.opaque.contains(&local) => Ok(Mentions::No),
            Some(value) => self.mentions(walk, value, under_constructors),
            None if walk
                .types_after
                .is_some_and(|after| local.made_since(after)) =>
            {
                let mentions = self.mentions(walk, node.type_(), false)?;
                Ok(match mentions {
                    Mentions::UnderConstructors => Mentions::Somewhere,
                    other @ (Mentions::No | Mentions::Somewhere | Mentions::Waits(_)) => other,
                })
            }
            None => Ok(Mentions::No),
        }
    }

    /// The values of a run, each standing under constructors where
    /// `under_constructors`.
    /// What the proof of the cast of a field of a row of two sides is
    /// written with (`CastProof::OfRow`): the binders of the fields, what
    /// the row's binders were given, and the fields of each side before
    /// the field cast.
    fn mentions_of_row_proof(
        &mut self,
        walk: &mut Walk<'_>,
        (row, fields, given): (crate::value::Over, crate::value::Closure, Arguments),
    ) -> Result<Mentions, Wrong> {
        let Some((_, sides, parameters)) = self.machine.region()[row].sides() else {
            return Err(Wrong::malformed());
        };
        let node = self.machine.region()[fields];
        let mut mentions = self.mentions_term(walk, node)?;
        mentions = mentions.and(self.mentions_arguments(walk, given, false)?);
        for field in 0..given.count().saturating_sub(parameters) {
            for position in [2, 3] {
                let Some(value) = self.machine.region().argument(sides, 4 * field + position)
                else {
                    return Err(Wrong::malformed());
                };
                mentions = mentions.and(self.mentions(walk, value, false)?);
            }
        }
        Ok(mentions)
    }

    fn mentions_arguments(
        &mut self,
        walk: &mut Walk<'_>,
        arguments: Arguments,
        under_constructors: bool,
    ) -> Result<Mentions, Wrong> {
        let mut mentions = Mentions::No;
        for position in 0..arguments.count() {
            let Some(value) = self.machine.region().argument(arguments, position) else {
                continue;
            };
            mentions = mentions.and(self.mentions(walk, value, under_constructors)?);
        }
        Ok(mentions)
    }
}

/// What of `mentions.rs` the layers of the rules above conversion run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export
/// it. Each method is written once, in the `impl` below.
pub trait MentionsForRules<'s> {
    /// A former at new variables for its parameters, and the variables.
    fn at_variables(&mut self, former: Mention) -> Rule<(RigidNode, Vec<Local>)>;
    /// Every member a value mentions, as written, once for each place.
    fn mentioned_globals(&mut self, value: Value, met: &mut Vec<Global>) -> Result<(), Wrong>;
    /// How a value mentions what a walk looks for. `under_constructors`
    /// says the value stands under constructors and tuples only.
    fn mentions(
        &mut self,
        walk: &mut Walk<'_>,
        value: Value,
        under_constructors: bool,
    ) -> Result<Mentions, Wrong>;
    /// A term read in an environment, as written: each member it
    /// mentions, and each value of the environment it reads.
    fn mentions_term(
        &mut self,
        walk: &mut Walk<'_>,
        closure: ClosureNode,
    ) -> Result<Mentions, Wrong>;
}

impl<'s> MentionsForRules<'s> for Converting<'_, 's> {
    fn at_variables(&mut self, former: Mention) -> Rule<(RigidNode, Vec<Local>)> {
        let parameters = self.machine.parameters(self.writer, former.global())?;
        let declared = self.machine.declared_type(self.writer, former)?;
        let mut variables = Vec::with_capacity(parameters as usize);
        let arguments = match self.settled_head(declared)?.function_type() {
            Some(closure) => {
                let mut telescope = self.telescope_of(closure)?;
                for _ in 0..parameters {
                    variables.push(self.bind(&mut telescope)?);
                }
                Some(self.given(&telescope)).filter(|given| given.count() > 0)
            }
            None => None,
        };
        let node = RigidNode::new(former, arguments);
        Ok((node, variables))
    }

    fn mentioned_globals(&mut self, value: Value, met: &mut Vec<Global>) -> Result<(), Wrong> {
        let mut sought = |found: Met| {
            if let Met::Global(global) = found {
                met.push(global);
            }
            false
        };
        let mut walk = Walk::new(&mut sought);
        self.mentions(&mut walk, value, false)?;
        Ok(())
    }

    // tidy(as_it_stands): whether a value mentions a variable or a member, as written
    fn mentions(
        &mut self,
        walk: &mut Walk<'_>,
        value: Value,
        under_constructors: bool,
    ) -> Result<Mentions, Wrong> {
        let value = self.machine.force(self.writer, value)?;
        if !walk.values.insert((value, under_constructors)) {
            return Ok(Mentions::No);
        }
        let found = |under: bool| {
            if under {
                Mentions::UnderConstructors
            } else {
                Mentions::Somewhere
            }
        };
        self.nested(|check| {
            if let Some(rigid) = value.as_it_stands().application(check.machine.region()) {
                if (walk.sought)(Met::Global(rigid.global())) {
                    return Ok(found(under_constructors));
                }
                let Some(arguments) = rigid.arguments() else {
                    return Ok(Mentions::No);
                };
                // The fields of a constructor are data; its parameters,
                // and the arguments of a former, are not. A value stands
                // under a constructor only where values are one by their
                // constructors: a class of a quotient may be one with a
                // class of another value (`values_of.rs`).
                // What stands under no constructor, and the fields that
                // stand under this one.
                let (before_fields, fields) = match value
                    .as_it_stands()
                    .constructor_applied(check.machine.region())
                {
                    Some(node) => {
                        let former = check
                            .machine
                            .former_of(check.writer, node.global())
                            .ok_or(Wrong::malformed())?;
                        let by_constructors = check.values_of(former).by_constructors().is_some();
                        match (by_constructors, walk.values_only) {
                            (true, true) => (Arguments::NONE, node.fields()),
                            (true, false) => (node.parameters(), node.fields()),
                            (false, true) => (node.fields(), Arguments::NONE),
                            (false, false) => (node.arguments(), Arguments::NONE),
                        }
                    }
                    None => (arguments, Arguments::NONE),
                };
                return Ok(check
                    .mentions_arguments(walk, before_fields, false)?
                    .and(check.mentions_arguments(walk, fields, under_constructors)?));
            }
            match value.as_it_stands() {
                // A member applied is read above.
                ValueForm::Rigid(_)
                | ValueForm::Constructed(_)
                | ValueForm::Sort(..)
                | ValueForm::Suspended(_) => Ok(Mentions::No),
                ValueForm::Local(local) => check.mentions_local(walk, local, under_constructors),
                ValueForm::Unknown(flexible) => {
                    let unknown = check.machine.region()[flexible].unknown();
                    (walk.sought)(Met::Unknown(unknown));
                    Ok(Mentions::Waits(unknown))
                }
                ValueForm::Tuple(tuple) => {
                    let fields = check.machine.region()[tuple].fields();
                    check.mentions_arguments(walk, fields, under_constructors)
                }
                // A literal mentions its type, and what it holds stands
                // under the constructors it is read as.
                ValueForm::Literal(literal) => match check.machine.region()[literal] {
                    LiteralNode::Natural { of, .. } => {
                        check.mentions(walk, Value::rigid(of), false)
                    }
                    LiteralNode::Word { of, .. } => check.mentions(walk, of, false),
                    LiteralNode::Offset { of, rest, .. } => {
                        let type_ = check.mentions(walk, Value::rigid(of), false)?;
                        Ok(type_.and(check.mentions(walk, rest, under_constructors)?))
                    }
                    LiteralNode::List { of, items } => {
                        let type_ = check.mentions(walk, Value::rigid(of), false)?;
                        let items = match items {
                            ListItems::Each(items) => {
                                check.mentions_arguments(walk, items, under_constructors)?
                            }
                            ListItems::Repeated { item, .. } => {
                                check.mentions(walk, item, under_constructors)?
                            }
                        };
                        Ok(type_.and(items))
                    }
                },
                // A row type mentions what its two types and the proofs of its
                // casts mention, and a tuple type of binders what its
                // binders and the values given before them mention.
                ValueForm::Over(over) => {
                    let node = check.machine.region()[over];
                    if let Some((closure, given, _)) = node.binders() {
                        let binders = check.machine.region()[closure];
                        let mentions = check.mentions_term(walk, binders)?;
                        return Ok(mentions.and(check.mentions_arguments(walk, given, false)?));
                    }
                    let Some((_, _, left, right, _, proofs)) = node.over() else {
                        return Err(Wrong::malformed());
                    };
                    let sides = [left, right];
                    let mut mentions = check.mentions_arguments(walk, proofs, false)?;
                    for side in sides {
                        mentions = mentions.and(match check.mentions(walk, side, false)? {
                            Mentions::UnderConstructors => Mentions::Somewhere,
                            other @ (Mentions::No | Mentions::Somewhere | Mentions::Waits(_)) => {
                                other
                            }
                        });
                    }
                    Ok(mentions)
                }
                ValueForm::FunctionType(closure)
                | ValueForm::Function(closure)
                | ValueForm::TupleType(closure) => {
                    let node = check.machine.region()[closure];
                    check.mentions_term(walk, node)
                }
                ValueForm::Neutral(neutral) => {
                    let node = check.machine.region()[neutral];
                    let mut mentions = match node.of() {
                        Some(of) => check.mentions(walk, Value::neutral(of), false)?,
                        None => match node.head() {
                            Head::Local(local) => check.mentions_local(walk, local, false)?,
                            Head::Unknown(flexible) => {
                                let unknown = check.machine.region()[flexible].unknown();
                                (walk.sought)(Met::Unknown(unknown));
                                Mentions::Waits(unknown)
                            }
                            Head::Definition(mention) => {
                                if (walk.sought)(Met::Global(mention.global())) {
                                    Mentions::Somewhere
                                } else {
                                    Mentions::No
                                }
                            }
                            Head::Cast(cast) => {
                                let cast = check.machine.region()[cast];
                                let mut mentions = Mentions::No;
                                let given = match cast.proof() {
                                    Some(crate::value::CastProof::Given(proof)) => Some(proof),
                                    Some(crate::value::CastProof::OfRow { row, fields, given }) => {
                                        let written = (row, fields, given);
                                        mentions = check.mentions_of_row_proof(walk, written)?;
                                        None
                                    }
                                    None => None,
                                };
                                for part in [
                                    Some(cast.from()),
                                    Some(cast.to()),
                                    Some(cast.value()),
                                    given,
                                    match cast.seen() {
                                        Some(crate::value::Seen::Sized(statement)) => {
                                            Some(statement)
                                        }
                                        _ => None,
                                    },
                                ]
                                .into_iter()
                                .flatten()
                                {
                                    mentions = mentions.and(check.mentions(walk, part, false)?);
                                }
                                mentions
                            }
                            Head::Member(rigid) => {
                                match check.mentions(walk, Value::rigid(rigid), false)? {
                                    Mentions::UnderConstructors => Mentions::Somewhere,
                                    other @ (Mentions::No
                                    | Mentions::Somewhere
                                    | Mentions::Waits(_)) => other,
                                }
                            }
                            Head::Join(closure, _)
                            | Head::Decided(closure)
                            | Head::Unopened(closure) => {
                                let node = check.machine.region()[closure];
                                check.mentions_term(walk, node)?
                            }
                            Head::Ap(ap) => {
                                let ap = check.machine.region()[ap];
                                let mut mentions = Mentions::No;
                                for part in [ap.family(), ap.left(), ap.right(), ap.proof()] {
                                    mentions = mentions.and(check.mentions(walk, part, false)?);
                                }
                                mentions
                            }
                        },
                    };
                    mentions = mentions.and(match node.elimination() {
                        Some(Elimination::Apply(arguments)) => {
                            check.mentions_arguments(walk, arguments, false)?
                        }
                        Some(
                            Elimination::Case(closure, _)
                            | Elimination::Address(closure, Addressed::Field(_)),
                        ) => {
                            let node = check.machine.region()[closure];
                            check.mentions_term(walk, node)?
                        }
                        Some(Elimination::Address(closure, Addressed::View(values))) => {
                            let node = check.machine.region()[closure];
                            check
                                .mentions_term(walk, node)?
                                .and(check.mentions_arguments(walk, values, false)?)
                        }
                        Some(Elimination::Project(_)) | None => Mentions::No,
                    });
                    Ok(mentions)
                }
            }
        })
    }

    fn mentions_term(
        &mut self,
        walk: &mut Walk<'_>,
        closure: ClosureNode,
    ) -> Result<Mentions, Wrong> {
        let (instance, environment) = (closure.instance(), closure.environment());
        let mut mentions = Mentions::No;
        // A term, and where it stands in the term walked: the solution of
        // an unknown is written outside the binders opened since the
        // unknown was made.
        let mut work = vec![(closure.term(), Inside::ROOT)];
        while let Some((term, inside)) = work.pop() {
            self.machine.step()?;
            if !walk.terms.insert((instance, term, environment, inside)) {
                continue;
            }
            // What is read of the environment, or of another block, is
            // walked with nothing of the term held.
            let leaf = match self.machine.form(self.writer, instance, term) {
                Form::Variable(index) => Some(Ok(index)),
                Form::Mention(target, _) => Some(Err(target)),
                Form::Sort(..)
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
                | Form::Unknown { .. } => None,
            };
            match leaf {
                Some(Ok(index)) => {
                    let Some(outside) = inside.outside(index) else {
                        continue;
                    };
                    if let Ok(value) = self.machine.lookup(environment, outside) {
                        mentions = mentions.and(match self.mentions(walk, value, false)? {
                            Mentions::UnderConstructors => Mentions::Somewhere,
                            other @ (Mentions::No | Mentions::Somewhere | Mentions::Waits(_)) => {
                                other
                            }
                        });
                    }
                    continue;
                }
                Some(Err(target)) => {
                    let global = self.machine.resolve(self.writer, instance, target);
                    if (walk.sought)(Met::Global(global)) {
                        mentions = mentions.and(Mentions::Somewhere);
                    }
                    continue;
                }
                None => {}
            }
            match self.machine.form(self.writer, instance, term).unknown() {
                Some((unknown, under)) => match self.writer.solution(unknown) {
                    Some(solution) => work.push((solution, inside.solution(under))),
                    None => mentions = mentions.and(Mentions::Waits(unknown)),
                },
                None => self
                    .machine
                    .parts(self.writer, instance, term, &mut |part, binders| {
                        work.push((part, inside.under(binders)));
                    }),
            }
        }
        Ok(mentions)
    }
}

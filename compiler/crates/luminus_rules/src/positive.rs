//! Positivity (`language/syntax.md`, Inductive types, Positivity): a type
//! of a block stands in the fields of the constructors of the block only
//! strictly positively, and in no index.
//!
//! The types of one block are checked together, each an occurrence in the
//! fields of every other. A declared former is read by the polarities its
//! declaration states, as the walk of a type reads them (`walk.rs`), but
//! this is no property of that walk: it reads a type as written, forced
//! and not at its weak head, and opens the definitions it calls one at a
//! time, so that it tells a definition met inside its own opening, which
//! it reads by the parameters the definition uses positively. A field's
//! type is read as a value, with what is suspended computed and the definitions it calls opened one at a time,
//! by its head:
//!
//! - a function type: no occurrence in the type of a binder, and the
//!   result read on;
//! - a tuple type: each field read on;
//! - a type of the block applied: no occurrence in an argument, so
//!   `F(Self)` is refused;
//! - a `type` of another block applied: an argument for a parameter that
//!   the constructors of that `type` use only positively is read on, and
//!   any other argument holds no occurrence. A constructor is read alike
//!   for a type of the block and for a parameter (`constructors_stand`):
//!   strictly positive in its fields, and in no index of its result;
//! - a declared former applied: an argument for a binder its declaration
//!   states `contained` is read on, one it states `unused` holds anything,
//!   since no value holds it, and any other holds no occurrence. A
//!   `positive` one holds none either: the model reads the meaning of a
//!   type by a fixed point through its fields, which a `positive`
//!   argument, as the `Get` of a `Trade`, is not (`model/README.md`).
//!   A binder the declaration does not name is mixed, as Agda reads a
//!   postulate with no `POLARITY` pragma
//!   (`TypeChecking/Positivity.hs`). Rocq and Lean read an axiom as
//!   positive in nothing (`kernel/indtypes.ml`, `kernel/inductive.cpp`),
//!   having no declaration that states more;
//! - a `match` that waits, alone or under a call or a field: where its
//!   scrutinee, the types of the variables the scrutinee reads and its
//!   motive hold no occurrence, and no constructor of the block, each
//!   branch is read on, with the call or the field applied to it. Then no
//!   value being defined chooses the branch. The hypotheses of a branch
//!   equate the scrutinee and the indices of its type with the
//!   constructor, at that type, so what they hold is in the types the
//!   scrutinee reads. A `match` on an address reads the value in a cell
//!   through the token at it, and holds no occurrence in its branches;
//! - a call of a definition, a member of a block or a function written
//!   in a body that calls itself, which is a join point (`luminus_rules_typing`,
//!   `join.rs`): its head opened, what stands over it run on that, and
//!   read on. A call of it inside its own opening is not opened again: an
//!   argument for a parameter it uses only positively is read on, any
//!   other holds no occurrence, and its body is read once with each
//!   parameter a variable, so that an occurrence it holds at other
//!   arguments than those opened is seen. A join point is read in the
//!   scope it was made in, which every call of it inside its function
//!   shares, so its body may name a variable looked for as well as a type
//!   of the block. What the call gives holds an occurrence only as a
//!   type does, so a field of it, and a call of it on arguments that hold
//!   none, are read so too; a `match` on it is read as any `match` that
//!   waits, and anything else over it holds no occurrence. Agda reads an
//!   argument past the arity of a definition as `Mixed`, and a projection
//!   as a call of the projection, strictly positive in the record
//!   (`TypeChecking/Positivity/OccurrenceAnalysis.hs`, `Def`);
//! - a tuple, field by field, and a function, as a function type: what a
//!   definition gives may be a record of types or a family of them;
//! - anything else holds no occurrence: a variable applied, or a field
//!   of one, says nothing of how it uses its argument.
//!
//! The parameters a `type` or a definition uses only positively are the
//! greatest set that reads so: all of them at first, each that fails
//! taken away until none does, the set assumed for a mention of the same
//! `type` or definition met on the way. Agda finds the same by a graph
//! of occurrences (`TypeChecking/Positivity.hs`), under
//! `--occurrence-analysis` for a function, where a local function is
//! one lifted to the top level, the variables it closes over its leading
//! parameters; Lean and Rocq read a nested `type` by checking its
//! constructors again at the argument (`kernel/inductive.cpp`,
//! `elim_nested_inductive`; `kernel/indtypes.ml`,
//! `check_positivity_nested`) and refuse an occurrence under a `match`
//! that waits, or under a fixpoint that does not reduce. A join point
//! here is read with what it closes over as the values it was made
//! with: every call of it inside its function reads the same, so this
//! reads more than Agda's lifting and no less soundly.
//!
//! An occurrence in an index is refused wherever it stands: with a
//! function that tells whether a type has a value, `c: C(f(C(.No)))`
//! proves a contradiction (Lean 4, issue #2125).
//!
//! An occurrence is looked for as written (`mentions.rs`): a mention that
//! computing would remove still counts. A definition of the block that is
//! mentioned where no occurrence may stand counts as one, since its body
//! may compute to a type of the block.
//!
//! Time: one read of each field's type, as deep as its value, and one
//! walk of each part that may hold no occurrence. The positive
//! parameters of a `type`, of a definition, or of a join point in the
//! scope it was made in, are found once for each check: at most one
//! more round than it has parameters, each round a read of its fields,
//! or of its body, for each parameter still assumed. The body of a
//! definition that calls itself is read once more for each thing looked
//! for where a call of it inside its opening is met. Space: the answers
//! kept for each `type`, each definition and each join point met.

use luminus_rules_block_in_work::layer::HoldsWork;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::layer::{Aside, Gives};
use luminus_rules_conversion::rules_only::ConstructorsForRules;
use luminus_rules_conversion::rules_only::MentionsForRules;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_terms::{Branch, ConstructorNumber, Declaration, Member, Polarity, Target};
use luminus_values::value::ValueForm;

use crate::admission::check::Check;
use crate::value::{
    ClosureNode, Elimination, Environment, Head, Instance, Local, Mention, Neutral, RigidNode,
    Value,
};
use luminus_rules_block_in_work::layer::Nesting;
use luminus_rules_block_in_work::run::Rule;
use luminus_rules_block_in_work::run::{Refusal, Wrong};
use luminus_rules_conversion::mentions::{Mentions, Met, Walk};
use luminus_structures::{Heads, Map, SettledMap};
use luminus_terms::{Primitive, Term};

/// What is looked for.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Sought {
    /// A type of the block in work.
    Block,
    /// A parameter of a `type` or of a definition, as a variable.
    Parameter(Local),
}

/// A definition that calls itself: a member of a block, or a function
/// written in a body that calls itself, which is a join point
/// (`luminus_rules_typing`, `join.rs`) read in the scope it was made in.
#[derive(Clone, Copy)]
enum Itself {
    Member(Mention),
    /// The join point: its head alone, which every call of it inside
    /// its function is a call of, and the sequence and the cursor of the
    /// statement that binds it.
    Join {
        head: Neutral,
        sequence: crate::value::Closure,
        cursor: u32,
    },
}

/// What an answer is kept for: a member of a block, or a join point by
/// its statement and the scope it was made in.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Key {
    Member(crate::value::Source, Member),
    Join(Instance, Term, Environment, u32),
}

/// The state of one check of positivity.
struct Reading {
    /// The formers of the block.
    block: Vec<Member>,
    sought: Sought,
    /// The definitions opened on the way to what is read now.
    opened: Vec<Itself>,
    /// The cases that wait whose arms are being read, each its sequence
    /// and its cursor.
    matches: Vec<(ClosureNode, u32)>,
    /// The parameters each `type` and each definition uses only
    /// positively, once found.
    // tidy(table): an answer read again: the parameters each `type` and definition uses only
    // positively, in one check of positivity; an answer found while it leaned on an assumption of
    // an outer one is not kept (`SettledMap`)
    positive: SettledMap<Key, Vec<bool>>,
    /// Those being found, outermost first, with what is assumed of each.
    assumed: Vec<(Key, Vec<bool>)>,
    /// The heads of `assumed` an answer leaned on (`Heads`).
    heads: Heads,
    /// Whether the body of a definition, with each parameter a variable,
    /// holds what is looked for only strictly positively.
    // tidy(table): an answer read again: whether the body of a definition holds what is sought only
    // strictly positively, in one check of positivity; a call met while its body is read is assumed
    // to, and the answer of the read replaces it
    bodies: Map<(Key, Sought), bool>,
}

impl<'s> Check<'s> {
    /// Checks the formers of the block in work, which are all declared
    /// with their constructors. The answer is the first constructor that
    /// breaks the rule, with the number of the field among its binders,
    /// or none for an index of its result.
    ///
    /// # Errors
    ///
    /// The unknown a field waits on, and the bound of the check.
    pub(crate) fn positive(&mut self, formers: &[Member]) -> Rule<Option<(Member, Option<u32>)>> {
        let mut reading = Reading {
            block: formers.to_vec(),
            sought: Sought::Block,
            opened: Vec::new(),
            matches: Vec::new(),
            positive: SettledMap::new(),
            assumed: Vec::new(),
            heads: Heads::new(),
            bodies: Map::default(),
        };
        let root = self.machine.root();
        for &former in formers {
            let mention = {
                self.machine
                    .mention_of(&self.writer, root, Target::Own(former), None)
            }?;
            let (node, parameters) = self.converting().at_variables(mention)?;
            let broken = self.constructors_stand(&mut reading, node, parameters.len() as u32)?;
            if broken.is_some() {
                return Ok(broken);
            }
        }
        Ok(None)
    }

    /// The first constructor of a `type` applied, at `parameters`
    /// parameters, that holds what is looked for other than strictly
    /// positively: in a field, with the number of the field among its
    /// binders, or, with none, in an index of its result. It is the one
    /// reading of a `type`, for a type of the block as for a parameter of
    /// another `type`: a parameter that a constructor gives as an index,
    /// as `left` of `Equal`, whose `Reflexivity` gives it as `right`, is
    /// not used positively, as Agda reads one
    /// (`TypeChecking/Positivity.hs`, an occurrence in the target of a
    /// constructor). The row of `Equal` at two propositions is a pair of
    /// functions between them, so `Self` given there would stand to the
    /// left of an arrow.
    fn constructors_stand(
        &mut self,
        reading: &mut Reading,
        node: RigidNode,
        parameters: u32,
    ) -> Rule<Option<(Member, Option<u32>)>> {
        for of in self
            .machine
            .constructor_mentions(&self.writer, node.mention())
        {
            let (mut telescope, declared) = self.converting().fields_of(node, of)?;
            if let Some(telescope) = &mut telescope {
                let mut field = parameters;
                while telescope.given() < telescope.count() {
                    let type_ = self.converting().parameter(telescope)?;
                    if !self.strictly(reading, type_)? {
                        return Ok(Some((of.global().member(), Some(field))));
                    }
                    self.converting().bind(telescope)?;
                    field += 1;
                }
            }
            let result = match &telescope {
                Some(telescope) => self.converting().result(telescope)?,
                None => declared,
            };
            let Some(result) = self
                .converting()
                .settled_head(result)?
                .member_applied(self.machine.region())
            else {
                return Err(Wrong::ConstructorResult.into());
            };
            let given = result.given();
            for index in parameters..given.count() {
                let index = self.machine.region().argument(given, index);
                if self.occurs(reading, index.ok_or(Wrong::malformed())?, false)? {
                    return Ok(Some((of.global().member(), None)));
                }
            }
        }
        Ok(None)
    }

    /// Whether a value holds what is looked for. `choosing` asks it of
    /// what chooses a branch: a constructor of the block counts, and so
    /// does the type of each variable.
    fn occurs(&mut self, reading: &Reading, value: Value, choosing: bool) -> Rule<bool> {
        let mut globals = Vec::new();
        let sought = reading.sought;
        let mut met = |met: Met| match (met, sought) {
            (Met::Local(local), Sought::Parameter(parameter)) => local == parameter,
            (Met::Global(global), Sought::Block) => {
                if global.source().is_work() {
                    globals.push(global);
                }
                false
            }
            _ => false,
        };
        let mut walk = Walk::new(&mut met).values_only();
        if choosing {
            walk = walk.through_every_type();
        }
        match self.converting().mentions(&mut walk, value, false)? {
            Mentions::No => {}
            Mentions::Waits(unknown) => return Err(Refusal::Stuck(unknown)),
            Mentions::Somewhere | Mentions::UnderConstructors => return Ok(true),
        }
        for global in globals {
            let found = match self.machine.declaration(&self.writer, global) {
                Some(Declaration::Former { .. }) => reading.block.contains(&global.member()),
                Some(Declaration::Constructor { former, .. }) => {
                    choosing && reading.block.contains(&former)
                }
                // Its body may compute to a type of the block.
                Some(Declaration::Definition { .. } | Declaration::Declared { .. }) => true,
                Some(Declaration::External { .. } | Declaration::StaticCell { .. }) | None => false,
            };
            if found {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether a type holds what is looked for only strictly positively.
    // tidy(as_it_stands): positivity reads a type as written: an unknown is an arm of the `match`
    // beneath the question, which waits on it
    fn strictly(&mut self, reading: &mut Reading, type_: Value) -> Rule<bool> {
        self.state_mut().step()?;
        let type_ = self.machine.force(&self.writer, type_)?;
        self.nested(|check| {
            // As written: an unknown is read below, where it waits.
            if let Some(node) = type_.as_it_stands().application(check.machine.region()) {
                return check.strictly_applied(reading, type_, node);
            }
            match type_.as_it_stands() {
                ValueForm::Sort(..) => Ok(true),
                ValueForm::Unknown(flexible) => {
                    Err(Refusal::Stuck(check.machine.region()[flexible].unknown()))
                }
                ValueForm::Local(local) => match check.machine.region()[local].value() {
                    Some(value) => check.strictly(reading, value),
                    None => Ok(true),
                },
                // A function is read as a function type: what a definition
                // gives may be a family of types, which a call applies.
                ValueForm::FunctionType(closure) | ValueForm::Function(closure) => {
                    let mut telescope = check.converting().telescope_of(closure)?;
                    let stopped = check.over_binders(&mut telescope, |check, _, binder| {
                        Ok::<_, Refusal>(match check.occurs(reading, binder, false)? {
                            true => Gives::Stops(()),
                            false => Gives::Variable,
                        })
                    })?;
                    if stopped.is_some() {
                        return Ok(false);
                    }
                    let result = check.converting().result(&telescope)?;
                    check.strictly(reading, result)
                }
                ValueForm::TupleType(closure) => {
                    let mut telescope = check.converting().telescope_of(closure)?;
                    let not_strict = check.over_binders(&mut telescope, |check, _, field| {
                        Ok::<_, Refusal>(match check.strictly(reading, field)? {
                            true => Gives::Variable,
                            false => Gives::Stops(()),
                        })
                    })?;
                    Ok(not_strict.is_none())
                }
                // A tuple is read field by field: what a definition gives may
                // be a record of types, of which a projection takes one.
                ValueForm::Tuple(tuple) => {
                    let fields = check.machine.region()[tuple].fields();
                    for position in 0..fields.count() {
                        let field = check.machine.region().argument(fields, position);
                        if !check.strictly(reading, field.ok_or(Wrong::malformed())?)? {
                            return Ok(false);
                        }
                    }
                    Ok(true)
                }
                ValueForm::Neutral(neutral) => check.strictly_waiting(reading, neutral),
                // A member applied is read above.
                ValueForm::Rigid(_)
                | ValueForm::Constructed(_)
                | ValueForm::Suspended(_)
                | ValueForm::Over(_)
                | ValueForm::Literal(_) => Ok(!check.occurs(reading, type_, false)?),
            }
        })
    }

    /// A member that never unfolds, applied.
    fn strictly_applied(
        &mut self,
        reading: &mut Reading,
        whole: Value,
        node: RigidNode,
    ) -> Rule<bool> {
        let given = node.given();
        let argument = |check: &Self, position: u32| {
            check
                .machine
                .region()
                .argument(given, position)
                .ok_or(Wrong::malformed())
        };
        match self.machine.declaration(&self.writer, node.global()) {
            Some(Declaration::Former { parameters, .. }) => {
                let of_block = matches!(reading.sought, Sought::Block)
                    && node.global().source().is_work()
                    && reading.block.contains(&node.global().member());
                let positive = if of_block {
                    Vec::new()
                } else {
                    self.positive_parameters(reading, Itself::Member(node.mention()))?
                };
                for position in 0..given.count() {
                    let value = argument(self, position)?;
                    let read_on = position < parameters
                        && positive.get(position as usize).copied().unwrap_or(false);
                    let stands = if read_on {
                        self.strictly(reading, value)?
                    } else {
                        !self.occurs(reading, value, false)?
                    };
                    if !stands {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            // A declared former reads each argument as its declaration
            // states, and holds none of an argument it does not name.
            Some(Declaration::External { polarities, .. }) => {
                for position in 0..given.count() {
                    let value = argument(self, position)?;
                    let stands = match polarities.of(position) {
                        Polarity::Contained => self.strictly(reading, value)?,
                        Polarity::Unused => true,
                        Polarity::Positive | Polarity::Negative | Polarity::Mixed => {
                            !self.occurs(reading, value, false)?
                        }
                    };
                    if !stands {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => Ok(!self.occurs(reading, whole, false)?),
        }
    }

    /// A value that waits: a call of a definition, a `match`, or a
    /// variable under what eliminates it.
    fn strictly_waiting(&mut self, reading: &mut Reading, neutral: Neutral) -> Rule<bool> {
        let whole = Value::neutral(neutral);
        // The eliminations, from the head outward, each with the neutral
        // it ends.
        let mut chain = Vec::new();
        let mut at = Some(neutral);
        while let Some(neutral) = at {
            let node = self.machine.region()[neutral];
            chain.push((neutral, node.elimination()));
            at = node.of();
        }
        chain.reverse();
        let head = self.machine.region()[neutral].head();
        match head {
            Head::Unknown(flexible) => {
                Err(Refusal::Stuck(self.machine.region()[flexible].unknown()))
            }
            Head::Definition(mention) => {
                self.strictly_called(reading, neutral, &chain, Itself::Member(mention))
            }
            Head::Join(sequence, cursor) => {
                let (head, _) = *chain.first().ok_or(Wrong::malformed())?;
                let callee = Itself::Join {
                    head,
                    sequence,
                    cursor,
                };
                self.strictly_called(reading, neutral, &chain, callee)
            }
            // A cast, or a proof the checker wrote: a type of the block
            // stands nowhere in it.
            Head::Cast(_) | Head::Ap(_) | Head::Decided(_) | Head::Unopened(_) => {
                Ok(!self.occurs(reading, whole, false)?)
            }
            Head::Local(local) => {
                if self.machine.region()[local].value().is_some()
                    && let Some(opened) = self.machine.unfolded(&self.writer, neutral)?
                {
                    return self.strictly(reading, opened);
                }
                self.strictly_on_chain(reading, whole, &chain, Some(Value::local(local)))
            }
            // What a declared function gives, which nothing opens: a
            // `match` on it waits as one on a variable does.
            Head::Member(rigid) => {
                self.strictly_on_chain(reading, whole, &chain, Some(Value::rigid(rigid)))
            }
        }
    }

    /// A call of a definition that calls itself, with what stands over
    /// it: opened and read on, or, inside its own opening, read by the
    /// parameters it uses positively (`strictly_inside`).
    fn strictly_called(
        &mut self,
        reading: &mut Reading,
        neutral: Neutral,
        chain: &[(Neutral, Option<Elimination>)],
        callee: Itself,
    ) -> Rule<bool> {
        let whole = Value::neutral(neutral);
        let key = self.key(callee);
        let inside = reading
            .opened
            .iter()
            .any(|opened| self.same_itself(*opened, callee, key));
        if inside {
            return self.strictly_inside(reading, whole, chain, callee);
        }
        match self.opened_call(neutral, chain)? {
            Some(opened) => {
                reading.opened.push(callee);
                let stands = self.strictly(reading, opened);
                reading.opened.pop();
                stands
            }
            // A member declared ahead with no body yet, an action, or a
            // join point that is `unbounded`.
            None => Ok(!self.occurs(reading, whole, false)?),
        }
    }

    /// A call opened: the head alone opened, then what stands over it
    /// run on that. The head opens wherever evaluation would open the
    /// call but for the guard of the measure, which keeps a call on a
    /// field of a variable shut so that computing it does not open the
    /// next call without end (`luminus_values`, `opening.rs`, `measured`): a reading opens
    /// no call of a definition inside its own opening, so it needs no
    /// guard. A label, whose head opens only where it is called, is
    /// opened so.
    fn opened_call(
        &mut self,
        neutral: Neutral,
        chain: &[(Neutral, Option<Elimination>)],
    ) -> Rule<Option<Value>> {
        let (head, _) = *chain.first().ok_or(Wrong::malformed())?;
        let Some(mut opened) = self.machine.unfolded(&self.writer, head)? else {
            return Ok(self.machine.unfolded(&self.writer, neutral)?);
        };
        for &(_, elimination) in &chain[1..] {
            let elimination = elimination.ok_or(Wrong::malformed())?;
            opened = self
                .machine
                .eliminate_value(&self.writer, opened, elimination)?;
        }
        Ok(Some(opened))
    }

    /// A call of a definition inside its own opening, whatever stands
    /// over it. Its arguments are read by the parameters it uses
    /// positively, and its body once with each parameter a variable where
    /// it may name what is looked for (`body_stands`). Then what it gives
    /// holds what is looked for only strictly positively, as a type, a
    /// record of them or a family of them (`strictly`): a field of it
    /// does too, and so does a call of it on arguments that hold none.
    /// A `match` on it, or on a field of it, is read as any `match` that
    /// waits (`strictly_on_chain`); anything else over it holds none.
    fn strictly_inside(
        &mut self,
        reading: &mut Reading,
        whole: Value,
        chain: &[(Neutral, Option<Elimination>)],
        callee: Itself,
    ) -> Rule<bool> {
        let [(_, None), (_, Some(called)), over @ ..] = chain else {
            return Ok(!self.occurs(reading, whole, false)?);
        };
        let Some(arguments) = called.arguments() else {
            return Ok(!self.occurs(reading, whole, false)?);
        };
        if over
            .iter()
            .any(|(_, elimination)| elimination.and_then(Elimination::case).is_some())
        {
            return self.strictly_on_chain(reading, whole, chain, None);
        }
        let mut applied = Vec::new();
        for (_, elimination) in over {
            match elimination {
                Some(Elimination::Project(_)) => {}
                Some(Elimination::Apply(arguments)) => applied.push(*arguments),
                _ => return Ok(!self.occurs(reading, whole, false)?),
            }
        }
        let names = match (callee, reading.sought) {
            // A member names no variable of the reading.
            (Itself::Member(_), Sought::Block) | (Itself::Join { .. }, _) => true,
            (Itself::Member(_), Sought::Parameter(_)) => false,
        };
        if names && !self.body_stands(reading, callee)? {
            return Ok(false);
        }
        let positive = self.positive_parameters(reading, callee)?;
        for position in 0..arguments.count() {
            let value = self.machine.region().argument(arguments, position);
            let value = value.ok_or(Wrong::malformed())?;
            let stands = if positive.get(position as usize).copied().unwrap_or(false) {
                self.strictly(reading, value)?
            } else {
                !self.occurs(reading, value, false)?
            };
            if !stands {
                return Ok(false);
            }
        }
        for arguments in applied {
            for position in 0..arguments.count() {
                let value = self.machine.region().argument(arguments, position);
                if self.occurs(reading, value.ok_or(Wrong::malformed())?, false)? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// What an answer about a definition that calls itself is kept for.
    fn key(&self, callee: Itself) -> Key {
        match callee {
            Itself::Member(mention) => {
                let global = mention.global();
                Key::Member(global.source(), global.member())
            }
            Itself::Join {
                sequence, cursor, ..
            } => {
                let node = self.machine.region()[sequence];
                Key::Join(node.instance(), node.term(), node.environment(), cursor)
            }
        }
    }

    /// Whether two definitions that call themselves are one: a member of
    /// one block, or a join point of one statement made in one scope.
    fn same_itself(&self, one: Itself, other: Itself, key: Key) -> bool {
        match (one, other) {
            (Itself::Member(one), Itself::Member(other)) => {
                self.machine.same_global(one.global(), other.global())
            }
            (Itself::Join { .. }, Itself::Join { .. }) => self.key(one) == key,
            _ => false,
        }
    }

    /// A spine that waits, read by its first `match`: its scrutinee is
    /// what stands below it, `alone` where the `match` is on the head
    /// itself, and each branch is read on under what stands over it
    /// (`strictly_branches`). With no `match`, no type of the block
    /// occurs in it.
    fn strictly_on_chain(
        &mut self,
        reading: &mut Reading,
        whole: Value,
        chain: &[(crate::value::Neutral, Option<Elimination>)],
        alone: Option<Value>,
    ) -> Rule<bool> {
        let first = chain
            .iter()
            .position(|(_, elimination)| elimination.and_then(Elimination::case).is_some());
        let scrutinee = match first {
            Some(0) => alone,
            Some(first) => Some(Value::neutral(chain[first - 1].0)),
            None => None,
        };
        let (Some(first), Some(scrutinee)) = (first, scrutinee) else {
            return Ok(!self.occurs(reading, whole, false)?);
        };
        let Some(elimination) = chain[first]
            .1
            .filter(|elimination| elimination.case().is_some())
        else {
            return Err(Wrong::malformed().into());
        };
        let after: Vec<Elimination> = chain[first + 1..]
            .iter()
            .filter_map(|(_, elimination)| *elimination)
            .collect();
        self.strictly_branches(reading, whole, scrutinee, elimination, &after)
    }

    /// A case that waits on `scrutinee`, with the eliminations that stand
    /// over it: each arm is read on, under them, the case taken at each
    /// constructor it names over new fields, its branch or the rest of
    /// its sequence, and its default branch.
    fn strictly_branches(
        &mut self,
        reading: &mut Reading,
        whole: Value,
        scrutinee: Value,
        elimination: Elimination,
        after: &[Elimination],
    ) -> Rule<bool> {
        let Some((closure, cursor)) = elimination.case() else {
            return Err(Wrong::malformed().into());
        };
        let node = self.machine.region()[closure];
        let former = match self.converting().matched_type(scrutinee)? {
            Some(type_) => self
                .converting()
                .settled_head(type_)?
                .member_applied(self.machine.region()),
            None => None,
        };
        let motive = {
            let motive = self.machine.case_at(&self.writer, node, cursor)?.motive();
            self.machine
                .branch_body(&self.writer, node, motive, &[scrutinee])
        }?;
        let chooses = self.occurs(reading, scrutinee, true)? || {
            let sought = reading.sought;
            let mut globals = Vec::new();
            let mut met = |met: Met| match (met, sought) {
                (Met::Local(local), Sought::Parameter(parameter)) => local == parameter,
                (Met::Global(global), Sought::Block) => {
                    globals.push(global);
                    false
                }
                _ => false,
            };
            let mut walk = Walk::new(&mut met).values_only();
            let mentions = self.converting().mentions_term(&mut walk, motive)?;
            mentions != Mentions::No
                || globals.iter().any(|global| {
                    global.source().is_work() && reading.block.contains(&global.member())
                })
        };
        let again = reading
            .matches
            .iter()
            .any(|&(met, at)| at == cursor && self.machine.same_term(met, node));
        // A `match` on an address reads the value in a cell, through the
        // token at it: what is looked for stands in none of its branches
        // (`language/syntax.md`, Under a `match` that does not reduce).
        let case = self.machine.case_at(&self.writer, node, cursor)?;
        let in_cell = matches!(
            self.machine
                .form(&self.writer, node.instance(), case.scrutinee().term())
                .primitive(),
            Some((_, Primitive::Tag { .. }))
        );
        // A scrutinee whose weak head is a constructor, as a call of the
        // library conversion computes and evaluation leaves stuck
        // (`layout(T)`), takes the case at that constructor alone, as
        // conversion reads it: no other arm is of a value it can be, and
        // what an arm reads of the scrutinee's type is that constructor's.
        if !chooses && !again && !in_cell {
            let weak = self.converting().weak_head(scrutinee)?;
            if let Some((number, fields)) = self.machine.taken(&self.writer, weak)? {
                let count = fields.count() as usize;
                let mut branch = {
                    self.machine
                        .case_taken(&self.writer, (closure, cursor), (number, count), weak)
                }?;
                for elimination in after {
                    branch = {
                        self.machine
                            .eliminate_value(&self.writer, branch, *elimination)
                    }?;
                }
                reading.matches.push((node, cursor));
                let stands = self.strictly(reading, branch);
                reading.matches.pop();
                return stands;
            }
        }
        let Some(former) = former.filter(|_| !chooses && !again && !in_cell) else {
            return Ok(!self.occurs(reading, whole, false)?);
        };
        let constructors = self
            .machine
            .constructor_mentions(&self.writer, former.mention());
        let case = self.machine.case_arms(&self.writer, node, cursor)?;
        // The case taken at the value of each constructor it names, or its
        // default branch.
        let mut arms: Vec<Result<(ConstructorNumber, usize, Value), Branch>> = Vec::new();
        for (number, _) in case.named {
            let constructor = *number.item(&constructors).ok_or(Wrong::malformed())?;
            let constructed =
                self.converting()
                    .constructed(former, constructor, node.environment())?;
            arms.push(Ok((number, constructed.fields.len(), constructed.value)));
        }
        arms.extend(case.default.map(Err));
        reading.matches.push((node, cursor));
        let mut stands = Ok(true);
        for arm in arms {
            let mut branch = match arm {
                Ok((number, fields, value)) => self.machine.case_taken(
                    &self.writer,
                    (closure, cursor),
                    (number, fields),
                    value,
                ),
                Err(default) => self.machine.enter_branch(&self.writer, node, default, &[]),
            }?;
            for elimination in after {
                branch = {
                    self.machine
                        .eliminate_value(&self.writer, branch, *elimination)
                }?;
            }
            stands = self.strictly(reading, branch);
            if !matches!(stands, Ok(true)) {
                break;
            }
        }
        reading.matches.pop();
        stands
    }

    /// The parameters a `type`, or a definition that is a function, uses
    /// only positively.
    fn positive_parameters(&mut self, reading: &mut Reading, callee: Itself) -> Rule<Vec<bool>> {
        let key = self.key(callee);
        if let Some(known) = reading.positive.get(&key) {
            return Ok(known.clone());
        }
        if let Some(depth) = reading.assumed.iter().position(|(found, _)| *found == key) {
            reading.heads.lean_on(depth);
            return Ok(reading.assumed[depth].1.clone());
        }
        // The constructors of the `type`, or the body of the definition,
        // at new variables for the parameters.
        enum Read {
            Constructors(RigidNode),
            Body(Value),
        }
        let former = match callee {
            Itself::Member(mention) => self
                .machine
                .declaration(&self.writer, mention.global())
                .and_then(Declaration::former)
                .is_some()
                .then_some(mention),
            Itself::Join { .. } => None,
        };
        let (read, variables) = match former {
            Some(mention) => {
                let (node, variables) = self.converting().at_variables(mention)?;
                (Read::Constructors(node), variables)
            }
            None => match self.body_at_variables(callee)? {
                Some((body, variables)) => (Read::Body(body), variables),
                None => return Ok(Vec::new()),
            },
        };
        let depth = reading.assumed.len();
        let assumed = vec![true; variables.len()];
        reading.assumed.push((key, assumed));
        let sought = reading.sought;
        let opened = std::mem::take(&mut reading.opened);
        let matches = std::mem::take(&mut reading.matches);
        if let Read::Body(_) = read {
            reading.opened.push(callee);
        }
        let mut outcome = Ok(());
        'stable: loop {
            let mut changed = false;
            for (position, &variable) in variables.iter().enumerate() {
                if !reading.assumed[depth].1[position] {
                    continue;
                }
                reading.sought = Sought::Parameter(variable);
                let stands = match &read {
                    Read::Constructors(node) => self
                        .constructors_stand(reading, *node, variables.len() as u32)
                        .map(|broken| broken.is_none()),
                    Read::Body(body) => self.strictly(reading, *body),
                };
                match stands {
                    Ok(true) => {}
                    Ok(false) => {
                        reading.assumed[depth].1[position] = false;
                        changed = true;
                    }
                    Err(refusal) => {
                        outcome = Err(refusal);
                        break 'stable;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        reading.sought = sought;
        reading.opened = opened;
        reading.matches = matches;
        let (_, found) = reading.assumed.pop().ok_or(Wrong::malformed())?;
        outcome?;
        if let Some(settled) = reading.heads.leave(depth) {
            reading.positive.keep(key, found.clone(), settled);
        }
        Ok(found)
    }

    /// The body of a definition that is a function, at new variables for
    /// its parameters, each the variable its binder gives. None where it
    /// has no body or is no function. A join point is read in the scope
    /// it was made in: what its function reads of that scope is the value
    /// it was made with.
    fn body_at_variables(&mut self, callee: Itself) -> Rule<Option<(Value, Vec<Local>)>> {
        let function = match callee {
            Itself::Member(mention) => {
                let Some((_, body)) = self
                    .machine
                    .declaration(&self.writer, mention.global())
                    .and_then(Declaration::definition)
                else {
                    return Ok(None);
                };
                {
                    self.machine
                        .evaluate(&self.writer, mention.reading(), body, Environment::EMPTY)
                }?
            }
            Itself::Join { head, .. } => match self.machine.unfolded(&self.writer, head)? {
                Some(function) => function,
                None => return Ok(None),
            },
        };
        let Some(closure) = self.converting().settled_head(function)?.function() else {
            return Ok(None);
        };
        let mut telescope = self.converting().telescope_of(closure)?;
        let mut variables = Vec::with_capacity(telescope.count() as usize);
        while telescope.given() < telescope.count() {
            variables.push(self.converting().bind(&mut telescope)?);
        }
        Ok(Some((self.converting().result(&telescope)?, variables)))
    }

    /// Whether the body of a definition, with each parameter a variable,
    /// holds what is looked for only strictly positively. A member names
    /// a type of the block and no variable of the reading; a join point
    /// may name either, as the scope it was made in does.
    fn body_stands(&mut self, reading: &mut Reading, callee: Itself) -> Rule<bool> {
        let key = (self.key(callee), reading.sought);
        if let Some(known) = reading.bodies.get(&key) {
            return Ok(*known);
        }
        // A call of it met while its body is read adds nothing.
        reading.bodies.insert(key, true);
        let Some((body, _)) = self.body_at_variables(callee)? else {
            return Ok(true);
        };
        let opened = std::mem::replace(&mut reading.opened, vec![callee]);
        let matches = std::mem::take(&mut reading.matches);
        let stands = self.strictly(reading, body);
        reading.opened = opened;
        reading.matches = matches;
        let stands = stands?;
        reading.bodies.insert(key, stands);
        Ok(stands)
    }
}

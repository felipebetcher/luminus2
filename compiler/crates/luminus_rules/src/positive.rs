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
//! it reads by the parameters the definition uses positively. A field's type is read as a value, with what is
//! suspended computed and the definitions it calls opened one at a time,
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
//!   value being defined chooses the branch;
//! - a call of a definition: opened, and read on. A call of a definition
//!   inside its own opening is not opened again: an argument for a
//!   parameter the definition uses only positively is read on, any other
//!   holds no occurrence, and the body of the definition is read once
//!   with each parameter a variable, so that an occurrence it holds at
//!   other arguments than those opened is seen;
//! - anything else holds no occurrence: a variable applied, or a field
//!   of one, says nothing of how it uses its argument.
//!
//! The parameters a `type` or a definition uses only positively are the
//! greatest set that reads so: all of them at first, each that fails
//! taken away until none does, the set assumed for a mention of the same
//! `type` or definition met on the way. Agda finds the same by a graph
//! of occurrences (`TypeChecking/Positivity.hs`), under
//! `--occurrence-analysis` for a function; Lean and Rocq read a nested
//! `type` by checking its constructors again at the argument
//! (`kernel/inductive.cpp`, `elim_nested_inductive`; `kernel/indtypes.ml`,
//! `check_positivity_nested`) and refuse an occurrence under a `match`
//! that waits.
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
//! parameters of a `type` or of a definition cost at most one more read
//! of its fields, or of its body, than it has parameters, once for each
//! check. Space: the answers kept for each `type` and each definition
//! met.

use luminus_conversion::for_rules::ConvertingForRules;
use luminus_conversion::layer::{Aside, Gives};
use luminus_terms::{Declaration, Member, Polarity, Target};
use luminus_work::for_rules::WorkForRules;

use crate::check::Check;
use crate::evaluate::Arm;
use crate::value::{
    Arguments, ClosureNode, Elimination, Environment, Global, Head, Local, Mention, Neutral,
    RigidNode, Value,
};
use luminus_conversion::mentions::{Mentions, Met, Walk};
use luminus_structures::Map;
use luminus_work::layer::Nesting;
use luminus_work::run::Rule;
use luminus_work::run::{Refusal, Wrong};

/// What is looked for.
#[derive(Clone, Copy)]
enum Sought {
    /// A type of the block in work.
    Block,
    /// A parameter of a `type` or of a definition, as a variable.
    Parameter(Local),
}

/// The state of one check of positivity.
struct Reading {
    /// The formers of the block.
    block: Vec<Member>,
    sought: Sought,
    /// The definitions opened on the way to what is read now.
    opened: Vec<Global>,
    /// The `match`es that wait whose branches are being read.
    matches: Vec<ClosureNode>,
    /// The parameters each `type` and each definition uses only
    /// positively, once found.
    positive: Map<(crate::value::Source, Member), Vec<bool>>,
    /// Those being found, outermost first, with what is assumed of each.
    assumed: Vec<((crate::value::Source, Member), Vec<bool>)>,
    /// The outermost of them that an answer leaned on since it was last
    /// raised: an answer found while leaning on an outer one is not kept.
    leaned: usize,
    /// Whether the body of a definition, with each parameter a variable,
    /// holds a type of the block only strictly positively.
    bodies: Map<(crate::value::Source, Member), bool>,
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
            positive: Map::default(),
            assumed: Vec::new(),
            leaned: usize::MAX,
            bodies: Map::default(),
        };
        let root = self.state().root();
        for &former in formers {
            let mention = self.evaluating(|machine, work| {
                machine.mention_of(work, root, Target::Own(former), None)
            })?;
            let (node, parameters) = self.at_variables(mention)?;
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
            .state()
            .constructor_mentions(self.work(), node.mention())
        {
            let (mut telescope, declared) = self.fields_of(node, of)?;
            if let Some(telescope) = &mut telescope {
                let mut field = parameters;
                while telescope.given() < telescope.count() {
                    let type_ = self.parameter(telescope)?;
                    if !self.strictly(reading, type_)? {
                        return Ok(Some((of.global().member(), Some(field))));
                    }
                    self.bind(telescope)?;
                    field += 1;
                }
            }
            let result = match &telescope {
                Some(telescope) => self.result(telescope)?,
                None => declared,
            };
            let Value::Rigid(result) = self.weak_head(result)? else {
                return Err(Wrong::ConstructorResult.into());
            };
            let given = self.state().region()[result]
                .arguments()
                .unwrap_or(Arguments::NONE);
            for index in parameters..given.count() {
                let index = self.state().region().value(given.start() + index);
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
        match self.mentions(&mut walk, value, false)? {
            Mentions::No => {}
            Mentions::Waits(unknown) => return Err(Refusal::Stuck(unknown)),
            Mentions::Somewhere | Mentions::UnderConstructors => return Ok(true),
        }
        for global in globals {
            let found = match self.state().declaration(self.work(), global) {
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
    fn strictly(&mut self, reading: &mut Reading, type_: Value) -> Rule<bool> {
        self.state_mut().step()?;
        let type_ = self.evaluating(|machine, work| machine.force(work, type_))?;
        self.nested(|check| match type_ {
            Value::Sort(..) => Ok(true),
            Value::Unknown(flexible) => {
                Err(Refusal::Stuck(check.state().region()[flexible].unknown()))
            }
            Value::Local(local) => match check.state().region()[local].value() {
                Some(value) => check.strictly(reading, value),
                None => Ok(true),
            },
            Value::FunctionType(closure) => {
                let mut telescope = check.telescope_of(closure)?;
                let stopped = check.over_binders(&mut telescope, |check, _, binder| {
                    Ok::<_, Refusal>(match check.occurs(reading, binder, false)? {
                        true => Gives::Stops(()),
                        false => Gives::Variable,
                    })
                })?;
                if stopped.is_some() {
                    return Ok(false);
                }
                let result = check.result(&telescope)?;
                check.strictly(reading, result)
            }
            Value::TupleType(closure) => {
                let mut telescope = check.telescope_of(closure)?;
                let not_strict = check.over_binders(&mut telescope, |check, _, field| {
                    Ok::<_, Refusal>(match check.strictly(reading, field)? {
                        true => Gives::Variable,
                        false => Gives::Stops(()),
                    })
                })?;
                Ok(not_strict.is_none())
            }
            Value::Rigid(rigid) => {
                let node = check.state().region()[rigid];
                check.strictly_applied(reading, type_, node)
            }
            Value::Neutral(neutral) => check.strictly_waiting(reading, neutral),
            Value::Function(_)
            | Value::Tuple(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => Ok(!check.occurs(reading, type_, false)?),
        })
    }

    /// A member that never unfolds, applied.
    fn strictly_applied(
        &mut self,
        reading: &mut Reading,
        whole: Value,
        node: RigidNode,
    ) -> Rule<bool> {
        let given = node.arguments().unwrap_or(Arguments::NONE);
        let argument = |check: &Self, position: u32| {
            check
                .state()
                .region()
                .value(given.start() + position)
                .ok_or(Wrong::malformed())
        };
        match self.state().declaration(self.work(), node.global()) {
            Some(Declaration::Former { parameters, .. }) => {
                let of_block = matches!(reading.sought, Sought::Block)
                    && node.global().source().is_work()
                    && reading.block.contains(&node.global().member());
                let positive = if of_block {
                    Vec::new()
                } else {
                    self.positive_parameters(reading, node.mention())?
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
        let whole = Value::Neutral(neutral);
        // The eliminations, from the head outward, each with the neutral
        // it ends.
        let mut chain = Vec::new();
        let mut at = Some(neutral);
        while let Some(neutral) = at {
            let node = self.state().region()[neutral];
            chain.push((neutral, node.elimination()));
            at = node.of();
        }
        chain.reverse();
        let head = self.state().region()[neutral].head();
        match head {
            Head::Unknown(flexible) => {
                Err(Refusal::Stuck(self.state().region()[flexible].unknown()))
            }
            Head::Definition(mention) => {
                let global = mention.global();
                let inside = reading
                    .opened
                    .iter()
                    .any(|opened| self.state().same_global(*opened, global));
                if inside {
                    // A call of a definition inside its own opening.
                    let arguments = match chain[..] {
                        [(_, None), (_, Some(Elimination::Apply(arguments)))] => arguments,
                        _ => return Ok(!self.occurs(reading, whole, false)?),
                    };
                    if matches!(reading.sought, Sought::Block)
                        && !self.body_stands(reading, mention)?
                    {
                        return Ok(false);
                    }
                    let positive = self.positive_parameters(reading, mention)?;
                    for position in 0..arguments.count() {
                        let value = self.state().region().value(arguments.start() + position);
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
                    return Ok(true);
                }
                match self.evaluating(|machine, work| machine.unfolded(work, neutral))? {
                    Some(opened) => {
                        reading.opened.push(global);
                        let stands = self.strictly(reading, opened);
                        reading.opened.pop();
                        stands
                    }
                    // A member declared ahead with no body yet, or an
                    // action.
                    None => Ok(!self.occurs(reading, whole, false)?),
                }
            }
            // A cast, or a proof the checker wrote: a type of the block
            // stands nowhere in it.
            Head::Cast(_) | Head::Ap(_) | Head::Decided(_) | Head::Join(..) | Head::Unopened(_) => {
                Ok(!self.occurs(reading, whole, false)?)
            }
            Head::Local(local) => {
                if self.state().region()[local].value().is_some()
                    && let Some(opened) =
                        self.evaluating(|machine, work| machine.unfolded(work, neutral))?
                {
                    return self.strictly(reading, opened);
                }
                self.strictly_on_chain(reading, whole, &chain, Some(Value::Local(local)))
            }
            // What a declared function gives, which nothing opens: a
            // `match` on it waits as one on a variable does.
            Head::Member(rigid) => {
                self.strictly_on_chain(reading, whole, &chain, Some(Value::Rigid(rigid)))
            }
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
            .position(|(_, elimination)| matches!(elimination, Some(Elimination::Match(_))));
        let scrutinee = match first {
            Some(0) => alone,
            Some(first) => Some(Value::Neutral(chain[first - 1].0)),
            None => None,
        };
        let (Some(first), Some(scrutinee)) = (first, scrutinee) else {
            return Ok(!self.occurs(reading, whole, false)?);
        };
        let Some(Elimination::Match(closure)) = chain[first].1 else {
            return Err(Wrong::malformed().into());
        };
        let after: Vec<Elimination> = chain[first + 1..]
            .iter()
            .filter_map(|(_, elimination)| *elimination)
            .collect();
        self.strictly_branches(reading, whole, scrutinee, closure, &after)
    }

    /// A `match` that waits on `scrutinee`, with the eliminations that
    /// stand over it: each branch is read on, under them.
    fn strictly_branches(
        &mut self,
        reading: &mut Reading,
        whole: Value,
        scrutinee: Value,
        closure: crate::value::Closure,
        after: &[Elimination],
    ) -> Rule<bool> {
        let node = self.state().region()[closure];
        let former = match self.matched_type(scrutinee)? {
            Some(type_) => match self.weak_head(type_)? {
                Value::Rigid(former) => Some(self.state().region()[former]),
                _ => None,
            },
            None => None,
        };
        let motive = self.evaluating(|machine, work| {
            machine.branch_body(work, node, Arm::Motive, &[scrutinee])
        })?;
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
            let mentions = self.mentions_term(&mut walk, motive)?;
            mentions != Mentions::No
                || globals.iter().any(|global| {
                    global.source().is_work() && reading.block.contains(&global.member())
                })
        };
        let again = reading
            .matches
            .iter()
            .any(|met| self.state().same_term(*met, node));
        let Some(former) = former.filter(|_| !chooses && !again) else {
            return Ok(!self.occurs(reading, whole, false)?);
        };
        let constructors = self
            .state()
            .constructor_mentions(self.work(), former.mention());
        let (written, default) = self.state().match_branches(self.work(), node)?;
        let mut arms: Vec<(Arm, Vec<Value>)> = Vec::new();
        for (number, _) in written {
            let constructor = *constructors
                .get(number as usize)
                .ok_or(Wrong::malformed())?;
            let constructed = self.constructed(former, constructor, node.environment())?;
            let fields = constructed
                .fields
                .into_iter()
                .map(|field| field.0)
                .collect();
            arms.push((Arm::Constructor(number), fields));
        }
        if default {
            arms.push((Arm::Default, Vec::new()));
        }
        reading.matches.push(node);
        let mut stands = Ok(true);
        for (arm, fields) in arms {
            let mut branch =
                self.evaluating(|machine, work| machine.enter_branch(work, node, arm, &fields))?;
            for elimination in after {
                branch = self.evaluating(|machine, work| {
                    machine.eliminate_value(work, branch, *elimination)
                })?;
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
    fn positive_parameters(&mut self, reading: &mut Reading, mention: Mention) -> Rule<Vec<bool>> {
        let global = mention.global();
        let key = (global.source(), global.member());
        if let Some(known) = reading.positive.get(&key) {
            return Ok(known.clone());
        }
        if let Some(depth) = reading.assumed.iter().position(|(found, _)| *found == key) {
            reading.leaned = reading.leaned.min(depth);
            return Ok(reading.assumed[depth].1.clone());
        }
        // The constructors of the `type`, or the body of the definition,
        // at new variables for the parameters.
        enum Read {
            Constructors(RigidNode),
            Body(Value),
        }
        let (read, variables) = match self.state().declaration(self.work(), global) {
            Some(Declaration::Former { .. }) => {
                let (node, variables) = self.at_variables(mention)?;
                (Read::Constructors(node), variables)
            }
            _ => match self.body_at_variables(mention)? {
                Some((body, variables)) => (Read::Body(body), variables),
                None => return Ok(Vec::new()),
            },
        };
        let depth = reading.assumed.len();
        reading.assumed.push((key, vec![true; variables.len()]));
        let sought = reading.sought;
        let opened = std::mem::take(&mut reading.opened);
        let matches = std::mem::take(&mut reading.matches);
        if let Read::Body(_) = read {
            reading.opened.push(global);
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
        if reading.leaned >= depth {
            reading.leaned = usize::MAX;
            reading.positive.insert(key, found.clone());
        }
        Ok(found)
    }

    /// The body of a definition that is a function, at new variables for
    /// its parameters. None where it has no body or is no function.
    fn body_at_variables(&mut self, mention: Mention) -> Rule<Option<(Value, Vec<Local>)>> {
        let Some(Declaration::Definition { body, .. }) =
            self.state().declaration(self.work(), mention.global())
        else {
            return Ok(None);
        };
        let function = self.evaluating(|machine, work| {
            machine.evaluate(work, mention.reading(), body, Environment::EMPTY)
        })?;
        let Value::Function(closure) = self.weak_head(function)? else {
            return Ok(None);
        };
        let mut telescope = self.telescope_of(closure)?;
        let mut variables = Vec::with_capacity(telescope.count() as usize);
        while telescope.given() < telescope.count() {
            if let Value::Local(local) = self.bind(&mut telescope)? {
                variables.push(local);
            }
        }
        Ok(Some((self.result(&telescope)?, variables)))
    }

    /// Whether the body of a definition, with each parameter a variable,
    /// holds a type of the block only strictly positively.
    fn body_stands(&mut self, reading: &mut Reading, mention: Mention) -> Rule<bool> {
        let global = mention.global();
        let key = (global.source(), global.member());
        if let Some(known) = reading.bodies.get(&key) {
            return Ok(*known);
        }
        // A call of it met while its body is read adds nothing.
        reading.bodies.insert(key, true);
        let Some((body, _)) = self.body_at_variables(mention)? else {
            return Ok(true);
        };
        let opened = std::mem::replace(&mut reading.opened, vec![global]);
        let matches = std::mem::take(&mut reading.matches);
        let stands = self.strictly(reading, body);
        reading.opened = opened;
        reading.matches = matches;
        let stands = stands?;
        reading.bodies.insert(key, stands);
        Ok(stands)
    }
}

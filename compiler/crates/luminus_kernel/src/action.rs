//! Actions (`language/theory.md`, rule 6 of Rules): which definitions are
//! actions, and which calls are terms.
//!
//! **A definition** is an action when its type takes or gives a value used
//! once, or when its body, where it runs, mentions an action. The actions
//! of a block are the least set closed under that rule. Whoever writes a
//! block states the answer on each definition, with a rank
//! (`luminus_terms::Acts`), and the rules check it with no search: while a
//! body is typed, the rule of a mention and the rule of a call log each
//! reason they meet, the replay of the count keeps those that stand where
//! code runs (`count.rs`), and `stated_action` reads them against what is
//! stated. A definition stated no action has no reason that holds. One
//! stated an action has a reason of its own, or mentions a member of its
//! block stated an action at a lower rank, so that none is an action
//! through itself around a cycle. This is the certificate of a least fixed
//! point by a rank that decreases (Namjoshi, "Certifying model checkers",
//! CAV 2001), in place of the fixed point a checker would find again. The
//! flag itself is read at each mention as Lean's kernel reads `unsafe`
//! (`infer_constant`, `src/kernel/type_checker.cpp`). Time: O(1) for each
//! mention and each call, and O(the reasons of a member) to check its
//! flag. Space: one event for each mention that may run.
//!
//! **A call** is a term, or it gives a new value that only its result type
//! speaks of. `Check::call` asks here: the callee is an action, a tracked
//! function, a function whose body runs an action, or a function value
//! that is not known; or an argument for a binder in the program whose
//! type may hold a code address is not known to hold none that acts. A
//! function value is known where it computes to a function written in
//! place, to a definition or to a declared function. A variable is not,
//! but for one held `ghost` and for a binder its function's type calls
//! through, which each call of that function gives a known one. Time:
//! O(the binders) for the type of the callee, O(1) for a callee that is a
//! name, and for each argument that may hold code the parts of its value
//! down to the functions it holds.
//!
//! A call that is no term never reduces. A definition that is an action
//! does not unfold (`evaluate.rs`), and every other such call is kept out
//! of what is evaluated by one rule: a part a rule looks at or gives to a
//! binder holds no call that is no term (`Wrong::NewValueInsideExpression`),
//! so what such a call gives is always the name of a statement.
//!
//! **Not decided yet.** An elaborator does not know, while it writes a
//! cycle, which of its members are actions by their bodies. It answers
//! "not decided" for those (`Run::acts`), and a rule then goes on as if
//! the member were none and says where it leaned on that: the verdict
//! `Undecided` with the members, the binding marked provisional and
//! whether its value was opened (`Check::relied`), and `Run::leans` where
//! the call stands where nothing runs. The kernel's run decides every
//! member, so none of this is reached in it.

use luminus_terms::{Acts, Declaration, Form, Kind, Member, Read, Term};

use crate::check::Check;
use crate::class::Held;
use crate::count::Raised;
use crate::run::{Part, Refusal, Run, Wrong};
use crate::value::{
    Closure, Elimination, Global, Head, Holding, LiteralNode, Local, Neutral, Origin, Value,
};

/// What the rule of a call answers of the call.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Verdict {
    /// It is a function of its arguments.
    Term,
    /// It is a term where the members it leans on are no actions.
    Undecided,
    /// It gives a new value.
    NoTerm,
}

/// A reason for the member in work to be an action.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Reason {
    /// One that holds whatever the other members are: its type, a call
    /// through a function value whose type takes or gives a value used
    /// once, a mention of an action of another block.
    Own,
    /// A mention of a member of its block, which holds where that member
    /// is an action.
    Member(Member),
}

/// Where a function began among what its body may run.
#[derive(Clone, Copy, Debug)]
pub(crate) struct FunctionMark {
    pub(crate) surely: u32,
    pub(crate) leans: u32,
    pub(crate) raised: Raised,
}

/// What the body of a function ran, where it runs.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Ran {
    Nothing,
    /// An action.
    Action,
    /// Members not decided yet, kept at that range.
    Leans {
        start: u32,
        end: u32,
    },
}

type Rule<'s, T, R> = Result<T, Refusal<<R as Run<'s>>::Unknown>>;

impl<'s, R: Run<'s>> Check<'s, R> {
    /// Whether a member is an action; none where it is not decided yet.
    /// A declared function is one by its type alone. O(1), and O(the
    /// binders) the first time for a declared function.
    pub(crate) fn acts_of(&mut self, global: Global) -> Rule<'s, Option<bool>, R> {
        match self.state.declaration(&self.run, global, Part::Kind) {
            Some(Declaration::Definition { .. } | Declaration::Declared { .. }) => {
                Ok(match self.state.block_of(global) {
                    None => self.run.acts(global.member),
                    Some(block) => {
                        self.run.read(block, global.member, Part::Acts);
                        Some(block.acts(global.member).is_action())
                    }
                })
            }
            Some(Declaration::External { .. }) => {
                let key = (global.source.0, global.member);
                if self.state.shortcuts.kept
                    && let Some(known) = self.state.region.by_type.get(&key)
                {
                    return Ok(Some(*known));
                }
                let root = self.state.root;
                let type_ = self.state.declared_type(&self.run, global, root, None)?;
                let acts = match self.weak_head(type_)? {
                    Value::FunctionType(_) => self.takes_or_gives_used_once(type_)?,
                    _ => false,
                };
                self.state.region.by_type.insert(key, acts);
                Ok(Some(acts))
            }
            _ => Ok(Some(false)),
        }
    }

    /// The reason a mention of a member gives the member in work, where
    /// the mention may run: a member of the block in work by its name, and
    /// any other where it is an action.
    pub(crate) fn mention_runs(&mut self, global: Global) -> Rule<'s, (), R> {
        if self.count.erased > 0 || self.count.tracked > 0 || self.given_whole() {
            return Ok(());
        }
        let acts = self.acts_of(global)?;
        let defined = matches!(
            self.state.declaration(&self.run, global, Part::Kind),
            Some(Declaration::Definition { .. } | Declaration::Declared { .. })
        );
        if defined && self.state.block_of(global).is_none() {
            self.reason(Reason::Member(global.member), acts);
        } else if acts == Some(true) {
            self.reason(Reason::Own, acts);
        }
        Ok(())
    }

    /// Keeps what the body of a function of the block in work ran, for a
    /// call through that function. A driver says so once the function is
    /// written, with what its rule answered.
    pub fn function_ran(&mut self, function: Term, ran: Ran) {
        if ran != Ran::Nothing {
            self.state.region.ran.insert(function, ran);
        }
    }

    /// The verdict of a call by its callee alone: `function` of type
    /// `function_type`, which is a function type of kind `kind`. The
    /// second answer is whether the callee is an action that runs. The
    /// members it leans on are added to `members`.
    pub(crate) fn callee_verdict(
        &mut self,
        function: Value<R::Unknown>,
        function_type: Value<R::Unknown>,
        kind: Kind,
        members: &mut Vec<Member>,
    ) -> Rule<'s, (Verdict, bool), R> {
        match kind {
            // An erased function runs nothing: its call is what it
            // computes.
            Kind::Erased => return Ok((Verdict::Term, false)),
            Kind::Tracked => return Ok((Verdict::NoTerm, false)),
            Kind::Runs => {}
        }
        if self.takes_or_gives_used_once(function_type)? {
            // A call through a function value of such a type mentions an
            // action, whatever the value.
            self.reason(Reason::Own, Some(true));
            return Ok((Verdict::NoTerm, true));
        }
        let verdict = self.known(function, members)?;
        let callee = self.state.force(&self.run, function)?;
        let named = match callee {
            Value::Neutral(neutral) => {
                let node = self.state.region.neutrals[neutral.0];
                matches!(node.head, Head::Definition { .. }) && node.elimination.is_none()
            }
            _ => false,
        };
        Ok((verdict, verdict == Verdict::NoTerm && named))
    }

    /// Whether a value is closed and holds no action as it computes
    /// (`language/values.md`, What is closed): each function it holds is
    /// one written in place whose body runs no action, a definition that
    /// is no action, or a declared function. A variable of the program is
    /// not known, and neither is what waits on one. O(the parts of the
    /// value down to its functions).
    pub(crate) fn known(
        &mut self,
        value: Value<R::Unknown>,
        members: &mut Vec<Member>,
    ) -> Rule<'s, Verdict, R> {
        let mut value = self.state.force(&self.run, value)?;
        loop {
            match value {
                Value::Function(closure) => return Ok(self.ran_by(closure, members)),
                Value::Sort(..) | Value::FunctionType(_) | Value::TupleType(_) | Value::Over(_) => {
                    return Ok(Verdict::Term);
                }
                Value::Rigid(rigid) => {
                    let node = self.state.region.rigids[rigid.0];
                    let Some(arguments) = node.arguments else {
                        return Ok(Verdict::Term);
                    };
                    return self.all_known(arguments.start, arguments.count, members);
                }
                Value::Tuple(tuple) => {
                    let fields = self.state.region.tuples[tuple.0].fields;
                    return self.all_known(fields.start, fields.count, members);
                }
                // A number holds no function; a list holds its values.
                Value::Literal(literal) => {
                    return match self.state.region.literals[literal.0] {
                        LiteralNode::List { items, .. } => {
                            self.all_known(items.start, items.count, members)
                        }
                        _ => Ok(Verdict::Term),
                    };
                }
                Value::Local(local) => match self.state.opened_local(local) {
                    Some(bound) => {
                        value = self.state.force(&self.run, bound)?;
                    }
                    None => return self.variable_known(local),
                },
                Value::Neutral(neutral) => {
                    let node = self.state.region.neutrals[neutral.0];
                    if let (Head::Definition { global, .. }, None) = (node.head, node.elimination) {
                        return Ok(match self.acts_of(global)? {
                            Some(true) => Verdict::NoTerm,
                            Some(false) => Verdict::Term,
                            None => {
                                members.push(global.member);
                                Verdict::Undecided
                            }
                        });
                    }
                    match self.state.unfolded(&self.run, neutral)? {
                        Some(opened) => value = self.state.force(&self.run, opened)?,
                        None => {
                            return Ok(if self.field_held_ghost(neutral)? {
                                Verdict::Term
                            } else {
                                Verdict::NoTerm
                            });
                        }
                    }
                }
                Value::Unknown(_) | Value::Suspended(_) => return Ok(Verdict::NoTerm),
            }
        }
    }

    fn all_known(
        &mut self,
        start: u32,
        count: u32,
        members: &mut Vec<Member>,
    ) -> Rule<'s, Verdict, R> {
        let mut verdict = Verdict::Term;
        for position in 0..count {
            let part = self.state.region.value(start + position);
            let part = part.ok_or(Wrong::Malformed)?;
            verdict = verdict.max(self.nested(|check| check.known(part, members))?);
            if verdict == Verdict::NoTerm {
                break;
            }
        }
        Ok(verdict)
    }

    /// What a call through a function written in place runs.
    fn ran_by(&mut self, closure: Closure, members: &mut Vec<Member>) -> Verdict {
        let node = self.state.region.closures[closure.0];
        // A function of another block is reached only through a
        // definition that is no action, whose body runs none.
        if node.instance != self.state.root {
            return Verdict::Term;
        }
        match self.state.region.ran.get(&node.term) {
            None | Some(Ran::Nothing) => Verdict::Term,
            Some(Ran::Action) => Verdict::NoTerm,
            Some(&Ran::Leans { start, end }) => {
                let mut verdict = Verdict::Term;
                for at in start..end {
                    let member = self.leaned(at, at + 1)[0];
                    match self.run.acts(member) {
                        Some(true) => return Verdict::NoTerm,
                        Some(false) => {}
                        None => {
                            members.push(member);
                            verdict = Verdict::Undecided;
                        }
                    }
                }
                verdict
            }
        }
    }

    /// Whether a call through a variable is a term: the variable is held
    /// `ghost`, so it only mentions a function, or it is a binder that
    /// the type of its function calls through. A field bound out of a
    /// value is held `ghost` where the value is, at any depth of
    /// patterns: O(that depth).
    fn variable_known(&mut self, local: Local<R::Unknown>) -> Rule<'s, Verdict, R> {
        let node = self.state.region.locals[local.0];
        if node.called_through {
            return Ok(Verdict::Term);
        }
        let holding = match node.origin {
            Origin::Made => Holding::Erased,
            Origin::Bound(holding) | Origin::Field { holding, .. } => holding,
        };
        let mut ghost = match holding {
            Holding::Erased => true,
            Holding::Held { mark, tracked } => match self.held(mark, node.type_, Held::Linear) {
                Ok(Held::Ghost) => true,
                Ok(Held::Free) => tracked,
                Ok(_) | Err(Refusal::Stuck(_)) => false,
                Err(wrong) => return Err(wrong),
            },
        };
        // A field a pattern bound out of a value is held as the value
        // holds it: `ghost` out of a value held `ghost`
        // (`language/syntax.md`, Taking a value apart). The value is read
        // as it was written, before what a branch learned of it.
        if !ghost && let Origin::Field { from, .. } = node.origin {
            ghost = match from {
                Value::Local(outer) if outer != local => {
                    self.nested(|check| check.variable_known(outer))? == Verdict::Term
                }
                Value::Neutral(neutral) => self.field_held_ghost(neutral)?,
                _ => false,
            };
        }
        Ok(if ghost {
            Verdict::Term
        } else {
            Verdict::NoTerm
        })
    }

    /// Whether a value that waits on a variable is a field held `ghost`,
    /// or a field of a variable held so: a call through it is a term.
    /// O(the fields of the records from the variable to it).
    fn field_held_ghost(&mut self, neutral: Neutral<R::Unknown>) -> Rule<'s, bool, R> {
        let mut fields = Vec::new();
        let mut at = neutral;
        let local = loop {
            let node = self.state.region.neutrals[at.0];
            let Some(Elimination::Project(field)) = node.elimination else {
                return Ok(false);
            };
            fields.push(field);
            match (node.of, node.head) {
                (Some(of), _) => at = of,
                (None, Head::Local(local)) => break local,
                _ => return Ok(false),
            }
        };
        if self.nested(|check| check.variable_known(local))? == Verdict::Term {
            return Ok(true);
        }
        let mut type_ = self.state.region.locals[local.0].type_;
        let mut value = Value::Local(local);
        while let Some(field) = fields.pop() {
            let Some(record) = self.record(type_)? else {
                return Ok(false);
            };
            let (Some(mut telescope), true) = (record.telescope, field < record.fields()) else {
                return Ok(false);
            };
            for before in 0..field {
                let projected = self.state.project(&self.run, value, before)?;
                self.give(&mut telescope, projected)?;
            }
            let mark = self.next_binder(&telescope)?.mark;
            let field_type = self.parameter(&telescope)?;
            match self.held(mark, field_type, Held::Linear) {
                Ok(Held::Ghost) => return Ok(true),
                Ok(_) | Err(Refusal::Stuck(_)) => {}
                Err(wrong) => return Err(wrong),
            }
            value = self.state.project(&self.run, value, field)?;
            type_ = field_type;
        }
        Ok(false)
    }

    /// Whether a value of a type may hold a code address: the type is a
    /// function type that runs, or a tuple type or a `type` with a field
    /// of such a type, after substitution. A type that is not known holds
    /// none: the call that gives it a function is itself no term where
    /// the function is not known. A `type` met again inside itself adds
    /// nothing at arguments that convert, and counts as holding one at
    /// others. O(the fields), once for each type value.
    pub(crate) fn holds_code(&mut self, type_: Value<R::Unknown>) -> Rule<'s, bool, R> {
        let type_ = self.weak_head(type_)?;
        let floor = self.state.region.class_floor().1;
        if self.state.shortcuts.kept
            && let Some(known) = self.state.region.codes.get_since(type_, floor)
        {
            return Ok(known);
        }
        let depth = self.codes_inside.len();
        let holds = self.nested(|check| check.holds_code_head(type_))?;
        self.codes_inside.truncate(depth);
        if depth == 0 {
            self.state.region.codes.insert_since(type_, holds, floor);
        }
        Ok(holds)
    }

    fn holds_code_head(&mut self, type_: Value<R::Unknown>) -> Rule<'s, bool, R> {
        match type_ {
            Value::FunctionType(closure) => {
                let node = self.state.region.closures[closure.0];
                Ok(self.kind_read(node)? == Kind::Runs)
            }
            Value::TupleType(closure) => {
                let telescope = self.telescope_of(closure)?;
                self.fields_hold_code(telescope)
            }
            Value::Rigid(rigid) => {
                let node = self.state.region.rigids[rigid.0];
                let Some(Declaration::Former { parameters, .. }) =
                    self.state.declaration(&self.run, node.global, Part::Kind)
                else {
                    return Ok(false);
                };
                for at in 0..self.codes_inside.len() {
                    let crate::class::Inside::Former(global, arguments) = self.codes_inside[at]
                    else {
                        continue;
                    };
                    if self.state.same_global(global, node.global) {
                        return Ok(!self.same_arguments(arguments, node.arguments, parameters)?);
                    }
                }
                self.codes_inside
                    .push(crate::class::Inside::Former(node.global, node.arguments));
                let constructors = self.state.constructors(&self.run, node.global);
                let parameters = node.arguments.unwrap_or(crate::value::Arguments::NONE);
                for constructor in constructors {
                    let constructor = Global {
                        source: node.global.source,
                        member: constructor,
                    };
                    let declared =
                        self.state
                            .declared_type(&self.run, constructor, node.at, node.site)?;
                    let Value::FunctionType(closure) = self.weak_head(declared)? else {
                        continue;
                    };
                    let mut telescope = self.telescope_of(closure)?;
                    for position in 0..parameters.count {
                        let value = self.state.region.value(parameters.start + position);
                        self.give(&mut telescope, value.ok_or(Wrong::Malformed)?)
                            .map_err(|_| Wrong::FieldCount)?;
                    }
                    if self.fields_hold_code(telescope)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            _ => Ok(false),
        }
    }

    fn fields_hold_code(&mut self, mut telescope: crate::typing::Telescope) -> Rule<'s, bool, R> {
        while telescope.given() < telescope.count() {
            let mark = self.next_binder(&telescope)?.mark;
            let field = self.parameter(&telescope)?;
            if mark != Some(luminus_terms::Class::Ghost) && self.holds_code(field)? {
                return Ok(true);
            }
            let variable = self.state.region.local(field);
            self.give(&mut telescope, variable)?;
        }
        Ok(false)
    }

    /// The binders that the type of a function calls through: a later
    /// binder's type, or the result, holds a call whose callee is that
    /// binder (`language/theory.md`, rule 6 of Rules). It is read off the
    /// text of the type, once for each function type: O(the type), and
    /// O(1) after.
    pub(crate) fn called_through(&mut self, closure: Closure) -> Result<Vec<u32>, Wrong> {
        let node = self.state.region.closures[closure.0];
        let source = self.state.region.instances[node.instance.0].source;
        let key = (source.0, node.term);
        if self.state.shortcuts.kept
            && let Some(&(start, end)) = self.state.region.called.get(&key)
        {
            return Ok(self.state.region.called_positions[start as usize..end as usize].to_vec());
        }
        let mut called = Vec::new();
        match self.state.block_at(source) {
            None => calls_through(self.run.root(), node.term, &mut called),
            Some(block) => calls_through(&**block, node.term, &mut called),
        }
        called.sort_unstable();
        called.dedup();
        let positions = &mut self.state.region.called_positions;
        let start = positions.len() as u32;
        positions.extend_from_slice(&called);
        let end = positions.len() as u32;
        self.state.region.called.insert(key, (start, end));
        Ok(called)
    }

    /// Whether a rule opened the value of a provisional binding, so that
    /// what was typed leans on the members it was bound under being no
    /// actions.
    #[must_use]
    pub fn relied(&self, local: Local<R::Unknown>) -> bool {
        self.state.region.locals[local.0].relied
    }

    /// The members a provisional binding leans on; none for any other
    /// local.
    #[must_use]
    pub fn provisional(&self, local: Local<R::Unknown>) -> &[Member] {
        match self.state.region.locals[local.0].provisional {
            Some((start, end)) => &self.state.region.provisional[start as usize..end as usize],
            None => &[],
        }
    }

    /// Checks what is stated of a member of the block in work against the
    /// reasons its typing found (`take_reasons`): closed, and least.
    ///
    /// # Errors
    ///
    /// `ActionNotStated` where a reason holds and the member is stated no
    /// action; `ActionNotWitnessed` where it is stated an action and no
    /// reason shows it at its rank.
    pub fn stated_action(&mut self, member: Member, reasons: &[Reason]) -> Result<(), Wrong> {
        let stated = self.run.root().acts(member);
        let of = |other: Member| self.run.root().acts(other);
        match stated {
            Acts::No => {
                let holds = reasons.iter().any(|reason| match reason {
                    Reason::Own => true,
                    Reason::Member(other) => of(*other).is_action(),
                });
                if holds {
                    return Err(Wrong::ActionNotStated);
                }
            }
            Acts::Yes { rank } => {
                let witnessed = reasons.iter().any(|reason| match reason {
                    Reason::Own => true,
                    Reason::Member(other) => {
                        matches!(of(*other), Acts::Yes { rank: below } if below < rank)
                    }
                });
                if !witnessed {
                    return Err(Wrong::ActionNotWitnessed);
                }
            }
        }
        Ok(())
    }
}

/// The binders of a function type that a later binder's type or the
/// result calls through, by their positions.
fn calls_through<T: Read>(reader: &T, type_: Term, called: &mut Vec<u32>) {
    let Form::FunctionType {
        binders, result, ..
    } = reader.form(type_)
    else {
        return;
    };
    // A term, how many binders of the type stand before it, and how many
    // binders of its own were opened inside it.
    let mut work: Vec<(Term, u32, u32)> = Vec::new();
    for position in 1..binders.len() {
        work.push((binders.get(position).type_, position as u32, 0));
    }
    work.push((result, binders.len() as u32, 0));
    let mut seen = std::collections::HashSet::new();
    while let Some((term, before, inside)) = work.pop() {
        // A term that sees no binder of the type calls through none.
        if reader.free_range(term) <= inside || !seen.insert((term, before, inside)) {
            continue;
        }
        let mut part = |term: Term, more: u32| work.push((term, before, inside + more));
        match reader.form(term) {
            Form::Variable(_) | Form::Mention(..) | Form::Sort(..) | Form::Unknown { .. } => {}
            Form::Application {
                function,
                arguments,
            } => {
                if let Form::Variable(index) = reader.form(function)
                    && let Some(out) = index.checked_sub(inside)
                    && out < before
                {
                    called.push(before - 1 - out);
                }
                part(function, 0);
                for argument in arguments.iter() {
                    part(argument, 0);
                }
            }
            Form::FunctionType {
                binders,
                result: under,
                ..
            }
            | Form::Function {
                binders,
                body: under,
                ..
            } => {
                binders_parts(binders, &mut part);
                part(under, binders.len() as u32);
            }
            Form::TupleType { binders } => binders_parts(binders, &mut part),
            Form::Match {
                scrutinee,
                motive,
                branches,
                default,
                respects,
            } => {
                part(scrutinee, 0);
                let arms = std::iter::once(motive)
                    .chain(branches.iter().map(|(_, branch)| branch))
                    .chain(default)
                    .chain(respects);
                for branch in arms {
                    for (term, under) in reader.branch_form(branch).parts() {
                        part(term, under);
                    }
                }
            }
            Form::Sequence { statements, result } => {
                let mut names = 0;
                for statement in statements.iter() {
                    match statement {
                        luminus_terms::SequenceStatement::Bind { type_, value, .. } => {
                            part(type_, names);
                            part(value, names);
                            names += 1;
                        }
                        luminus_terms::SequenceStatement::Open { value, names: more } => {
                            part(value, names);
                            names += more.len() as u32;
                        }
                        luminus_terms::SequenceStatement::Take {
                            value,
                            names: more,
                            others,
                            default,
                            ..
                        } => {
                            part(value, names);
                            for (type_, under) in statement.stated() {
                                part(type_, names + under);
                            }
                            for branch in others.iter().map(|(_, branch)| branch).chain(default) {
                                for (term, under) in reader.branch_form(branch).parts() {
                                    part(term, names + under);
                                }
                            }
                            names += more.len() as u32;
                        }
                    }
                }
                part(result, names);
            }
            Form::Tuple { fields } => {
                for field in fields.iter() {
                    part(field, 0);
                }
            }
            Form::Projection { value, .. } => part(value, 0),
            Form::Number { type_, .. } => part(type_, 0),
            Form::Offset { type_, rest, .. } => {
                part(type_, 0);
                part(rest, 0);
            }
            Form::List { type_, items } => {
                part(type_, 0);
                for item in items.iter() {
                    part(item, 0);
                }
            }
            Form::Cast {
                from,
                to,
                proof,
                value,
            } => {
                for term in [from, to, proof, value] {
                    part(term, 0);
                }
            }
            Form::Ap {
                family,
                left,
                right,
                proof,
            } => {
                for term in [family, left, right, proof] {
                    part(term, 0);
                }
            }
        }
    }
}

fn binders_parts(binders: luminus_terms::Binders<'_>, part: &mut impl FnMut(Term, u32)) {
    for position in 0..binders.len() {
        let binder = binders.get(position);
        part(binder.type_, position as u32);
        if let luminus_terms::Default::Given(default) = binder.default {
            part(default, position as u32);
        }
    }
}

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
//! cycle, which of its members are actions by their bodies. The block in
//! work answers "not decided" for those until it states them
//! (`Read::acts`), and a rule then goes on as if
//! the member were none and says where it leaned on that: the verdict
//! `Undecided` with the members, the binding marked provisional and
//! whether its value was opened (`Check::relied`), and `Check::lean` where
//! the call stands where nothing runs. A frozen block decides every
//! member, so none of this is reached in the kernel's run.

use luminus_terms::Unknown;
use luminus_terms::{Acts, Declaration, Form, Kind, Member, Read, Term};

use crate::rules::check::Check;
use crate::rules::class::Held;
use crate::rules::count::Raised;
use crate::rules::run::{Part, Refusal, Wrong};
use crate::rules::value::{
    Closure, Elimination, Global, Head, Holding, LiteralNode, Local, Neutral, Origin, Value,
};
use luminus_structures::Set;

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

/// What a verdict not decided yet leans on: a member of the block in
/// work whose answer is not known yet, or a statement reserved in front
/// whose part is not walked yet (`Check::reserve`), which gives a new
/// value or a term once it is. The kernel's own run has neither.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Leaned {
    Member(Member),
    Reserved(Unknown),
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
    /// Whether the function is a lambda, which captures.
    pub(crate) lambda: bool,
    /// The erased positions around a function whose body is counted
    /// wherever it stands, given back where it ends.
    pub(crate) erased: u32,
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

type Rule<T> = Result<T, Refusal>;

impl<'s> Check<'s> {
    /// Whether a member is an action; none where it is not decided yet.
    /// A declared function is one by its type alone. O(1), and O(the
    /// binders) the first time for a declared function.
    pub(crate) fn acts_of(&mut self, global: Global) -> Rule<Option<bool>> {
        match self.state.declaration(&self.work, global, Part::Kind) {
            Some(Declaration::Definition { .. } | Declaration::Declared { .. }) => {
                Ok(match self.state.block_of(global) {
                    None => self.work.acts(global.member).map(Acts::is_action),
                    Some(block) => {
                        self.state.read_of(block, global, Part::Acts);
                        block.acts(global.member).map(Acts::is_action)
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
                let type_ = self.state.type_by_rule(&self.work, global)?;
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
    pub(crate) fn mention_runs(&mut self, global: Global) -> Rule<()> {
        if self.count.erased > 0 || self.count.tracked > 0 || self.given_whole() {
            return Ok(());
        }
        let acts = self.acts_of(global)?;
        let defined = matches!(
            self.state.declaration(&self.work, global, Part::Kind),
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
    pub(crate) fn function_ran(&mut self, function: Term, ran: Ran) {
        if ran != Ran::Nothing {
            self.state.region.keep_ran(function, ran);
        }
    }

    /// The verdict of a call by its callee alone: `function` of type
    /// `function_type`, which is a function type of kind `kind`; `looks`
    /// says the call is of a tracked function where nothing runs, which
    /// is a look or refused (`looks.rs`). The
    /// second answer is whether the callee is an action that runs. The
    /// members it leans on are added to `members`.
    pub(crate) fn callee_verdict(
        &mut self,
        function: Value,
        function_type: Value,
        kind: Kind,
        looks: bool,
        members: &mut Vec<Leaned>,
    ) -> Rule<(Verdict, bool)> {
        match kind {
            // An erased function runs nothing: its call is what it
            // computes.
            Kind::Erased => return Ok((Verdict::Term, false)),
            // A function the checker runs gives a value the checker
            // computes at each call, whatever its body runs.
            Kind::Checked => return Ok((Verdict::Term, false)),
            // A look where nothing runs takes none of its tokens and
            // changes none: it is a term (`looks.rs`); the rule of the call
            // refuses one that is no look once its arguments are given.
            // Any other call of a tracked function moves tokens.
            Kind::Tracked if looks => return Ok((Verdict::Term, false)),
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
        let callee = self.state.force(&self.work, function)?;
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
    pub(crate) fn known(&mut self, value: Value, members: &mut Vec<Leaned>) -> Rule<Verdict> {
        let mut value = self.state.force(&self.work, value)?;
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
                        value = self.state.force(&self.work, bound)?;
                    }
                    None => return self.variable_known(local),
                },
                Value::Neutral(neutral) => {
                    let node = self.state.region.neutrals[neutral.0];
                    if let (Head::Definition(mention), None) = (node.head, node.elimination) {
                        let global = mention.global();
                        return Ok(match self.acts_of(global)? {
                            Some(true) => Verdict::NoTerm,
                            Some(false) => Verdict::Term,
                            None => {
                                members.push(Leaned::Member(global.member));
                                Verdict::Undecided
                            }
                        });
                    }
                    match self.state.unfolded(&self.work, neutral)? {
                        Some(opened) => value = self.state.force(&self.work, opened)?,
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

    fn all_known(&mut self, start: u32, count: u32, members: &mut Vec<Leaned>) -> Rule<Verdict> {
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

    /// Whether what a verdict leaned on makes the call a new value; none
    /// where it is not decided yet: a member as the block in work states
    /// it, a statement reserved in front as what its part gave.
    fn leaned_now(&self, leaned: Leaned) -> Option<bool> {
        let root = &self.work;
        self.leaned_decided(leaned, |member| root.acts(member).map(Acts::is_action))
    }

    /// What a call through a function written in place runs.
    fn ran_by(&mut self, closure: Closure, members: &mut Vec<Leaned>) -> Verdict {
        let node = self.state.region.closures[closure.0];
        // A function of another block is reached only through a
        // definition that is no action, whose body runs none.
        if node.instance != self.state.root {
            return Verdict::Term;
        }
        self.ran_of(node.term, members)
    }

    /// What a call through a function of the block in work runs.
    fn ran_of(&mut self, term: Term, members: &mut Vec<Leaned>) -> Verdict {
        match self.state.region.ran.get(&term) {
            None | Some(Ran::Nothing) => Verdict::Term,
            Some(Ran::Action) => Verdict::NoTerm,
            Some(&Ran::Leans { start, end }) => {
                let mut verdict = Verdict::Term;
                for at in start..end {
                    let leaned = self.leaned(at, at + 1)[0];
                    match self.leaned_now(leaned) {
                        Some(true) => return Verdict::NoTerm,
                        Some(false) => {}
                        None => {
                            members.push(leaned);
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
    fn variable_known(&mut self, local: Local) -> Rule<Verdict> {
        let node = self.state.region.locals[local.0];
        if node.called_through {
            return Ok(Verdict::Term);
        }
        let holding = match node.origin {
            // A join point runs what its function runs, and nothing
            // through itself while its body is walked.
            Origin::Join { function } => {
                return Ok(function.map_or(Verdict::Term, |function| {
                    self.ran_of(function, &mut Vec::new())
                }));
            }
            // A constant is known: each copy is given its value.
            Origin::Made | Origin::Constant | Origin::Allocated => Holding::Erased,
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
    fn field_held_ghost(&mut self, neutral: Neutral) -> Rule<bool> {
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
            let fields = record.fields();
            let (Some(mut telescope), true) = (record.telescope, field < fields) else {
                return Ok(false);
            };
            for before in 0..field {
                let projected = self.state.project(&self.work, value, before)?;
                self.give(&mut telescope, projected)?;
            }
            let mark = self.next_binder(&telescope)?.mark;
            let field_type = self.parameter(&telescope)?;
            match self.held(mark, field_type, Held::Linear) {
                Ok(Held::Ghost) => return Ok(true),
                Ok(_) | Err(Refusal::Stuck(_)) => {}
                Err(wrong) => return Err(wrong),
            }
            value = self.state.project(&self.work, value, field)?;
            type_ = field_type;
        }
        Ok(false)
    }

    /// Whether a value of a type may hold a code address: the property of
    /// the walk of a type (`walk.rs`, `HoldsCode`).
    pub(crate) fn holds_code(&mut self, type_: Value) -> Rule<bool> {
        self.walk(&mut crate::rules::walk::HoldsCode, type_)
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
            None => calls_through(&self.work, node.term, &mut called),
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

    /// Checks what is stated of a member of the block in work against the
    /// reasons its typing found (`take_reasons`): closed, and least.
    ///
    /// # Errors
    ///
    /// `ActionNotStated` where a reason holds and the member is stated no
    /// action; `ActionNotWitnessed` where it is stated an action and no
    /// reason shows it at its rank.
    pub(crate) fn stated_action(
        &mut self,
        member: Member,
        reasons: &[Reason],
    ) -> Result<(), Wrong> {
        let of = |other: Member| self.work.acts(other).unwrap_or_default();
        let stated = of(member);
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
    let mut seen = Set::default();
    while let Some((term, before, inside)) = work.pop() {
        // A term that sees no binder of the type calls through none.
        if reader.free_range(term) <= inside || !seen.insert((term, before, inside)) {
            continue;
        }
        let form = reader.form(term);
        if let Form::Application { function, .. } = form
            && let Form::Variable(index) = reader.form(function)
            && let Some(out) = index.checked_sub(inside)
            && out < before
        {
            called.push(before - 1 - out);
        }
        let mut part = |term: Term, more: u32| work.push((term, before, inside + more));
        form.parts(|branch| reader.branch_form(branch), &mut part);
    }
}

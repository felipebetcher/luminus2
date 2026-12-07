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
//! code runs (`log.rs`), and `stated_action` reads them against what is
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
//! does not unfold (`luminus_values`, `opening.rs`), and every other such call is kept out
//! of what is evaluated by one rule: a part a rule looks at or gives to a
//! binder holds no call that is no term (`Wrong::NewValueInsideExpression`),
//! so what such a call gives is always the name of a statement.
//!
//! **Not decided yet.** A checker does not know, while it writes a
//! cycle, which of its members are actions by their bodies. The block in
//! work answers "not decided" for those until it states them
//! (`Read::acts`), and a rule then goes on as if
//! the member were none and says where it leaned on that: the verdict
//! `Undecided` with the members, the binding marked provisional and
//! whether its value was opened (`Check::relied`), and `Check::lean` where
//! the call stands where nothing runs. A block that stood decides every
//! member, so a mention of another block reaches none of this.

use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_rules_conversion::rules_only::WalkForRules;
use luminus_terms::{Acts, Declaration, Member, Read, Term};
use luminus_values::value::ValueForm;

use crate::layer::Counting;
use crate::log::Raised;
use crate::value::{
    Closure, Elimination, Global, Head, Holding, ListItems, Local, Neutral, Origin, Value,
};
use luminus_rules_block_in_work::entries::Leaned;
use luminus_rules_block_in_work::entries::Verdict;
use luminus_rules_block_in_work::layer::Nesting;
use luminus_rules_block_in_work::run::Rule;
use luminus_rules_block_in_work::run::{Refusal, Wrong};
use luminus_rules_conversion::class::Held;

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

/// Where a function began among what its body may run: made by the
/// count where the function begins, and moved into the one end of it
/// (`CountKept::function_ends`).
#[derive(Debug)]
#[must_use]
pub struct FunctionMark {
    /// Where the body of `main` stood around the function
    /// (`CountKept::main`), given back where it ends.
    pub(crate) around_main: Option<Option<crate::value::Global>>,
    pub(crate) surely: u32,
    pub(crate) leans: u32,
    pub(crate) raised: Raised,
    /// Whether the function is a lambda, which captures.
    pub(crate) lambda: bool,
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

impl<'s> Counting<'_, 's> {
    fn all_known(
        &mut self,
        run: crate::value::Arguments,
        members: &mut Vec<Leaned>,
    ) -> Rule<Verdict> {
        let mut verdict = Verdict::Term;
        for position in 0..run.count() {
            let part = self.machine.region().argument(run, position);
            let part = part.ok_or(Wrong::malformed())?;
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
        let root = &*self.writer;
        self.entries
            .leaned_decided(leaned, |member| root.acts(member).map(Acts::is_action))
    }

    /// What a call through a function written in place runs.
    fn ran_by(&mut self, closure: Closure, members: &mut Vec<Leaned>) -> Verdict {
        let node = self.machine.region()[closure];
        // A function of another block is reached only through a
        // definition that is no action, whose body runs none.
        if node.instance() != self.machine.root() {
            return Verdict::Term;
        }
        self.ran_of(node.term(), members)
    }

    /// What a call through a function of the block in work runs.
    fn ran_of(&mut self, term: Term, members: &mut Vec<Leaned>) -> Verdict {
        match self.count.memos().ran.get(&term) {
            None | Some(Ran::Nothing) => Verdict::Term,
            Some(Ran::Action) => Verdict::NoTerm,
            Some(&Ran::Leans { start, end }) => {
                let mut verdict = Verdict::Term;
                for at in start..end {
                    let leaned = self.count.leaned(at, at + 1)[0];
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
    // tidy(decides origin_constant): how a variable is held, for the verdict of a call through it
    // tidy(as_it_stands): the value a local was taken from, written by the rule that took it, read
    // as the local it is where it is one
    fn variable_known(&mut self, local: Local) -> Rule<Verdict> {
        let node = self.machine.region()[local];
        if self.count.memos().called_through(local) {
            return Ok(Verdict::Term);
        }
        let holding = match node.origin() {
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
            Holding::Held { mark, tracked } => {
                match self.converting().held(mark, node.type_(), Held::Linear) {
                    Ok(Held::Ghost) => true,
                    Ok(Held::Free) => tracked,
                    Ok(_) | Err(Refusal::Stuck(_)) => false,
                    Err(wrong) => return Err(wrong),
                }
            }
        };
        // A field a pattern bound out of a value is held as the value
        // holds it: `ghost` out of a value held `ghost`
        // (`language/syntax.md`, Taking a value apart). The value is read
        // as it was written, before what a branch learned of it.
        if !ghost && let Origin::Field { from, .. } = node.origin() {
            ghost = match from.as_it_stands() {
                ValueForm::Local(outer) if outer != local => {
                    self.nested(|check| check.variable_known(outer))? == Verdict::Term
                }
                ValueForm::Neutral(neutral) => self.field_held_ghost(neutral)?,
                ValueForm::Sort(..)
                | ValueForm::FunctionType(_)
                | ValueForm::Function(_)
                | ValueForm::Rigid(_)
                | ValueForm::Constructed(_)
                | ValueForm::TupleType(_)
                | ValueForm::Tuple(_)
                | ValueForm::Local(_)
                | ValueForm::Unknown(_)
                | ValueForm::Suspended(_)
                | ValueForm::Over(_)
                | ValueForm::Literal(_) => false,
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
    // tidy(decides spine_step): whether a field on the way is held ghost, at each node
    // tidy(ends): the fields of a projection read down its chain, a list that only shrinks
    fn field_held_ghost(&mut self, neutral: Neutral) -> Rule<bool> {
        let mut fields = Vec::new();
        let mut at = neutral;
        let local = loop {
            let node = self.machine.region()[at];
            let Some(field) = node.elimination().and_then(Elimination::projection) else {
                return Ok(false);
            };
            fields.push(field);
            match (node.of(), node.head()) {
                (Some(of), _) => at = of,
                (None, Head::Local(local)) => break local,
                _ => return Ok(false),
            }
        };
        if self.nested(|check| check.variable_known(local))? == Verdict::Term {
            return Ok(true);
        }
        let mut type_ = self.machine.region()[local].type_();
        let mut value = Value::local(local);
        while let Some(field) = fields.pop() {
            let Some(record) = self.converting().record(type_)? else {
                return Ok(false);
            };
            let fields = record.fields();
            let (Some(mut telescope), true) = (record.telescope, field < fields) else {
                return Ok(false);
            };
            for before in 0..field {
                let projected = self.machine.project(self.writer, value, before)?;
                self.converting().give(&mut telescope, projected)?;
            }
            let mark = self.converting().next_binder(&telescope)?.mark;
            let field_type = self.converting().parameter(&telescope)?;
            match self.converting().held(mark, field_type, Held::Linear) {
                Ok(Held::Ghost) => return Ok(true),
                Ok(_) | Err(Refusal::Stuck(_)) => {}
                Err(wrong) => return Err(wrong),
            }
            value = self.machine.project(self.writer, value, field)?;
            type_ = field_type;
        }
        Ok(false)
    }
}

/// What of this module the layers of the rules above the count run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export it.
/// Each method is written once, in the `impl` below.
pub trait ActionForRules<'s> {
    /// Whether a member is an action; none where it is not decided yet.
    /// A declared function is one by its type alone, which waits where
    /// that type waits on an unknown: only an answer of a type known is
    /// kept. O(1), and O(the binders) the first time for a declared
    /// function.
    fn acts_of(&mut self, global: Global) -> Rule<Option<bool>>;

    /// Whether a value is closed and holds no action as it computes
    /// (`language/values.md`, What is closed): each function it holds is
    /// one written in place whose body runs no action, a definition that
    /// is no action, or a declared function. A variable of the program is
    /// not known, and neither is what waits on one. O(the parts of the
    /// value down to its functions).
    fn known(&mut self, value: Value, members: &mut Vec<Leaned>) -> Rule<Verdict>;

    /// Whether a value of a type may hold a code address: the property of
    /// the walk of a type (`holds.rs`, `HoldsCode`).
    fn holds_code(&mut self, type_: Value) -> Rule<bool>;
}

impl<'s> ActionForRules<'s> for Counting<'_, 's> {
    fn acts_of(&mut self, global: Global) -> Rule<Option<bool>> {
        match self.machine.declaration(self.writer, global) {
            Some(Declaration::Definition { .. } | Declaration::Declared { .. }) => {
                Ok(match self.machine.block_of(global) {
                    None => self.writer.acts(global.member()).map(Acts::is_action),
                    Some(block) => block.acts(global.member()).map(Acts::is_action),
                })
            }
            Some(Declaration::External { .. }) => {
                let key = (global.source(), global.member());
                if self.work.limits().tuning.shortcuts.kept
                    && let Some(known) = self.count.memos().by_type.get(&key)
                {
                    return Ok(Some(*known));
                }
                let type_ = self.machine.type_by_rule(self.writer, global)?;
                // A type that waits on an unknown is not known to be no
                // function type: the answer waits, and nothing is kept.
                if let Some(unknown) = self.converting().waits_on(type_)? {
                    return Err(Refusal::Stuck(unknown));
                }
                let acts = match self.converting().settled_head(type_)?.function_type() {
                    Some(_) => self.converting().takes_or_gives_used_once(type_)?,
                    None => false,
                };
                self.count.memos_mut().by_type.insert(key, acts);
                Ok(Some(acts))
            }
            _ => Ok(Some(false)),
        }
    }

    // tidy(as_it_stands): the verdict of a value, an argument or a part, as it stands: an unknown
    // there is read `NoTerm`, the verdict that claims the least; the callee of a call comes settled
    // (`Callee`)
    fn known(&mut self, value: Value, members: &mut Vec<Leaned>) -> Rule<Verdict> {
        let mut value = self.machine.force(self.writer, value)?;
        loop {
            // The callee as written, which the call cannot wait for.
            if let Some(node) = value.as_it_stands().application(self.machine.region()) {
                let Some(arguments) = node.arguments() else {
                    return Ok(Verdict::Term);
                };
                return self.all_known(arguments, members);
            }
            match value.as_it_stands() {
                ValueForm::Function(closure) => return Ok(self.ran_by(closure, members)),
                // A member applied is read above.
                ValueForm::Rigid(_)
                | ValueForm::Constructed(_)
                | ValueForm::Sort(..)
                | ValueForm::FunctionType(_)
                | ValueForm::TupleType(_)
                | ValueForm::Over(_) => {
                    return Ok(Verdict::Term);
                }
                ValueForm::Tuple(tuple) => {
                    let fields = self.machine.region()[tuple].fields();
                    return self.all_known(fields, members);
                }
                // A number holds no function; a list holds its values.
                ValueForm::Literal(literal) => match self.machine.region()[literal].list() {
                    Some((_, ListItems::Each(items))) => return self.all_known(items, members),
                    // One item taken many times is known as the item is.
                    Some((_, ListItems::Repeated { item, .. })) => {
                        value = self.machine.force(self.writer, item)?;
                    }
                    None => return Ok(Verdict::Term),
                },
                ValueForm::Local(local) => match self.machine.opened_local(local) {
                    Some(bound) => {
                        value = self.machine.force(self.writer, bound)?;
                    }
                    None => return self.variable_known(local),
                },
                ValueForm::Neutral(neutral) => {
                    let node = self.machine.region()[neutral];
                    if let (Some(mention), None) = (node.head().definition(), node.elimination()) {
                        let global = mention.global();
                        return Ok(match self.acts_of(global)? {
                            Some(true) => Verdict::NoTerm,
                            Some(false) => Verdict::Term,
                            None => {
                                members.push(Leaned::Member(global.member()));
                                Verdict::Undecided
                            }
                        });
                    }
                    match self.machine.unfolded(self.writer, neutral)? {
                        Some(opened) => value = self.machine.force(self.writer, opened)?,
                        None => {
                            return Ok(if self.field_held_ghost(neutral)? {
                                Verdict::Term
                            } else {
                                Verdict::NoTerm
                            });
                        }
                    }
                }
                ValueForm::Unknown(_) | ValueForm::Suspended(_) => return Ok(Verdict::NoTerm),
            }
        }
    }

    fn holds_code(&mut self, type_: Value) -> Rule<bool> {
        self.converting()
            .walk(&mut luminus_rules_conversion::holds::HoldsCode, type_)
    }
}

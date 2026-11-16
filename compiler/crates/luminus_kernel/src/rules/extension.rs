//! The door between the core rules and what stands beside them.
//!
//! The core is the rules of types and of the count of uses. A subject
//! beside it, as memory is, is an `Extension`: the core asks it the
//! questions below and knows nothing else of it. So a subject is added,
//! or changed, with no line of the core changing, and the core names
//! none. A question answers none where what is asked is not the
//! extension's, and the core then goes on by its own rules.
//!
//! Who runs the rules names the extensions it runs them with
//! (`Run::Law`). Every run names the same ones
//! (`crate::Law`), so a block is written and admitted under one
//! set of rules.
//!
//! A question is asked only where the core has no rule of its own for
//! what it reads: a declared function with no body, a form the core has
//! no rule for. Each costs what the extension's rule costs, and the call
//! through the door is a direct call, found when the compiler is built:
//! rustc keeps its trait solver apart from who runs it the same way, by
//! a trait and no table of functions (`rustc_type_ir`, `Interner`).

use luminus_terms::{Form, Known, Term};

use crate::rules::check::Check;
use crate::rules::convert::{Mode, Next};
use crate::rules::evaluate::{Control, State};
use crate::rules::run::{Refusal, Run, Wrong};
use crate::rules::typed::Typed;
use crate::rules::typing::Telescope;
use crate::rules::value::{Arguments, ClosureNode, Environment, RigidNode, Value};

/// What a rule of typing answers through the door.
pub type Rule<'s, T, R> = Result<T, Refusal<<R as Run<'s>>::Unknown>>;

/// What a rule gives where it applies, by the question of the core it
/// answers.
pub type Computes<'s, R> = fn(
    &mut Check<'s, R>,
    RigidNode,
    &[Arguments],
) -> Result<Option<Value<<R as Run<'s>>::Unknown>>, Wrong>;
pub type CallType<'s, R> = fn(
    &mut Check<'s, R>,
    Value<<R as Run<'s>>::Unknown>,
    &Telescope,
) -> Rule<'s, Value<<R as Run<'s>>::Unknown>, R>;
pub type Evaluates<'s, R> = fn(
    &mut State<'s, <R as Run<'s>>::Unknown>,
    &R,
    ClosureNode,
) -> Result<Control<<R as Run<'s>>::Unknown>, Wrong>;
pub type Types<'s, R> =
    fn(&mut Check<'s, R>, Term, Environment) -> Rule<'s, Typed<<R as Run<'s>>::Unknown>, R>;
pub type Checks<'s, R> = fn(
    &mut Check<'s, R>,
    Term,
    Environment,
    Value<<R as Run<'s>>::Unknown>,
) -> Rule<'s, Typed<<R as Run<'s>>::Unknown>, R>;
pub type Same<'s, R> = fn(
    &mut Check<'s, R>,
    Value<<R as Run<'s>>::Unknown>,
    Value<<R as Run<'s>>::Unknown>,
    Mode,
) -> Result<Next<<R as Run<'s>>::Unknown>, Wrong>;

/// Whether a term is of a form a rule is about.
pub type OfForm<'s, R> = for<'t> fn(&Form<'t, <R as Run<'s>>::Unknown>) -> bool;

/// One rule of an extension: when it applies, and what it gives. The
/// core reads the rules of every extension as one list, so what the
/// kernel knows beside its own calculus is that list.
#[allow(private_interfaces)]
pub enum Rule_<'s, R: Run<'s>> {
    /// A call of a declared function stated a known name computes.
    Computes {
        name: &'static str,
        of: fn(&Known) -> bool,
        to: Computes<'s, R>,
    },
    /// A call of a declared function stated a known name is typed
    /// otherwise than by the result of its function type.
    CallType {
        name: &'static str,
        of: fn(&Known) -> bool,
        is: CallType<'s, R>,
    },
    /// A term of a form evaluates.
    Evaluates {
        name: &'static str,
        form: OfForm<'s, R>,
        to: Evaluates<'s, R>,
    },
    /// A finished term of a form has a type.
    Types {
        name: &'static str,
        form: OfForm<'s, R>,
        is: Types<'s, R>,
    },
    /// A finished term of a form with no type of its own is checked
    /// against a type.
    Checks {
        name: &'static str,
        form: OfForm<'s, R>,
        against: Checks<'s, R>,
    },
    /// Two values at their weak heads, of these shapes, are compared.
    Same {
        name: &'static str,
        shapes: fn(&Value<<R as Run<'s>>::Unknown>, &Value<<R as Run<'s>>::Unknown>) -> bool,
        when: Same<'s, R>,
    },
}

impl<'s, R: Run<'s>> Rule_<'s, R> {
    /// The question the rule answers, and its name.
    #[must_use]
    pub fn listed(&self) -> (&'static str, &'static str) {
        match self {
            Self::Computes { name, .. } => ("computes", name),
            Self::CallType { name, .. } => ("types a call", name),
            Self::Evaluates { name, .. } => ("evaluates", name),
            Self::Types { name, .. } => ("types", name),
            Self::Checks { name, .. } => ("checks", name),
            Self::Same { name, .. } => ("compares", name),
        }
    }
}

/// A subject beside the core: the list of its rules. The questions
/// below are how the core asks the list; an extension writes none.
#[allow(private_interfaces)]
pub trait Extension<'s, R: Run<'s>> {
    /// The rules of the extension.
    fn rules<'a>() -> &'a [Rule_<'s, R>];

    /// The name of the extension.
    fn name() -> &'static str {
        ""
    }

    /// Every rule of the extension, with the name of the extension it
    /// is of.
    fn each(visit: &mut dyn FnMut(&'static str, &Rule_<'s, R>)) {
        for rule in Self::rules() {
            visit(Self::name(), rule);
        }
    }

    fn computes(
        check: &mut Check<'s, R>,
        member: RigidNode,
        runs: &[Arguments],
    ) -> Option<Result<Option<Value<R::Unknown>>, Wrong>> {
        let known = check.known_name(member.global())?;
        let to = Self::rules().iter().find_map(|rule| match rule {
            Rule_::Computes { of, to, .. } if of(&known) => Some(*to),
            _ => None,
        })?;
        Some(to(check, member, runs))
    }

    fn call_type(
        check: &mut Check<'s, R>,
        function: Value<R::Unknown>,
        telescope: &Telescope,
    ) -> Option<Rule<'s, Value<R::Unknown>, R>> {
        let known = match check.state.force(&check.run, function) {
            Ok(Value::Rigid(rigid)) => {
                check.known_name(check.state.region.rigids[rigid.0].global())?
            }
            Ok(_) => return None,
            Err(wrong) => return Some(Err(wrong.into())),
        };
        let is = Self::rules().iter().find_map(|rule| match rule {
            Rule_::CallType { of, is, .. } if of(&known) => Some(*is),
            _ => None,
        })?;
        Some(is(check, function, telescope))
    }

    fn evaluates(
        state: &mut State<'s, R::Unknown>,
        run: &R,
        closure: ClosureNode,
    ) -> Option<Result<Control<R::Unknown>, Wrong>> {
        let form = state.form(run, closure.instance, closure.term);
        let to = Self::rules().iter().find_map(|rule| match rule {
            Rule_::Evaluates { form: of, to, .. } if of(&form) => Some(*to),
            _ => None,
        })?;
        Some(to(state, run, closure))
    }

    fn typed(
        check: &mut Check<'s, R>,
        term: Term,
        environment: Environment,
    ) -> Option<Rule<'s, Typed<R::Unknown>, R>> {
        let form = luminus_terms::Read::form(check.run.root(), term);
        let is = Self::rules().iter().find_map(|rule| match rule {
            Rule_::Types { form: of, is, .. } if of(&form) => Some(*is),
            _ => None,
        })?;
        Some(is(check, term, environment))
    }

    fn checked(
        check: &mut Check<'s, R>,
        term: Term,
        environment: Environment,
        expected: Value<R::Unknown>,
    ) -> Option<Rule<'s, Typed<R::Unknown>, R>> {
        let form = luminus_terms::Read::form(check.run.root(), term);
        let against = Self::rules().iter().find_map(|rule| match rule {
            Rule_::Checks {
                form: of, against, ..
            } if of(&form) => Some(*against),
            _ => None,
        })?;
        Some(against(check, term, environment, expected))
    }

    fn same(
        check: &mut Check<'s, R>,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
        mode: Mode,
    ) -> Option<Result<Next<R::Unknown>, Wrong>> {
        let when = Self::rules().iter().find_map(|rule| match rule {
            Rule_::Same { shapes, when, .. } if shapes(&left, &right) => Some(*when),
            _ => None,
        })?;
        Some(when(check, left, right, mode))
    }
}

/// Two extensions are one: each question is asked of the first, then of
/// the second.
impl<'s, R: Run<'s>, A: Extension<'s, R>, B: Extension<'s, R>> Extension<'s, R> for (A, B) {
    fn rules<'a>() -> &'a [Rule_<'s, R>] {
        &[]
    }

    fn each(visit: &mut dyn FnMut(&'static str, &Rule_<'s, R>)) {
        A::each(visit);
        B::each(visit);
    }

    fn computes(
        check: &mut Check<'s, R>,
        member: RigidNode,
        runs: &[Arguments],
    ) -> Option<Result<Option<Value<R::Unknown>>, Wrong>> {
        A::computes(check, member, runs).or_else(|| B::computes(check, member, runs))
    }

    fn typed(
        check: &mut Check<'s, R>,
        term: Term,
        environment: Environment,
    ) -> Option<Rule<'s, Typed<R::Unknown>, R>> {
        A::typed(check, term, environment).or_else(|| B::typed(check, term, environment))
    }

    fn evaluates(
        state: &mut State<'s, R::Unknown>,
        run: &R,
        closure: ClosureNode,
    ) -> Option<Result<Control<R::Unknown>, Wrong>> {
        A::evaluates(state, run, closure).or_else(|| B::evaluates(state, run, closure))
    }

    fn same(
        check: &mut Check<'s, R>,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
        mode: Mode,
    ) -> Option<Result<Next<R::Unknown>, Wrong>> {
        A::same(check, left, right, mode).or_else(|| B::same(check, left, right, mode))
    }

    fn checked(
        check: &mut Check<'s, R>,
        term: Term,
        environment: Environment,
        expected: Value<R::Unknown>,
    ) -> Option<Rule<'s, Typed<R::Unknown>, R>> {
        A::checked(check, term, environment, expected)
            .or_else(|| B::checked(check, term, environment, expected))
    }

    fn call_type(
        check: &mut Check<'s, R>,
        function: Value<R::Unknown>,
        telescope: &Telescope,
    ) -> Option<Rule<'s, Value<R::Unknown>, R>> {
        A::call_type(check, function, telescope)
            .or_else(|| B::call_type(check, function, telescope))
    }
}

/// What the extensions keep while a check runs: one state for each
/// extension that asked for one, saved and restored with the check
/// (`Check::checkpoint`). The core holds them and reads none: a state is
/// found by its type, and an extension keeps that type to itself, so
/// only the extension reaches what it keeps. O(the extensions that keep
/// a state) to find one, and to save them.
pub struct States {
    kept: Vec<Box<dyn Kept>>,
}

/// A state the core can copy without knowing what it is.
trait Kept: std::any::Any {
    fn copied(&self) -> Box<dyn Kept>;
    fn opened(&mut self) -> &mut dyn std::any::Any;
}

impl<S: Clone + 'static> Kept for S {
    fn copied(&self) -> Box<dyn Kept> {
        Box::new(self.clone())
    }

    fn opened(&mut self) -> &mut dyn std::any::Any {
        self
    }
}

impl States {
    pub(crate) fn new() -> Self {
        Self { kept: Vec::new() }
    }

    /// The state of the type asked, made empty where the check has none
    /// yet.
    pub(crate) fn of<S: Default + Clone + 'static>(&mut self) -> &mut S {
        let found = self
            .kept
            .iter_mut()
            .position(|kept| kept.opened().is::<S>());
        let at = found.unwrap_or_else(|| {
            self.kept.push(Box::new(S::default()));
            self.kept.len() - 1
        });
        self.kept[at]
            .opened()
            .downcast_mut()
            .expect("the state found is of the type asked")
    }

    /// The states as they stand, to come back to.
    pub(crate) fn saved(&self) -> Self {
        Self {
            kept: self.kept.iter().map(|kept| (**kept).copied()).collect(),
        }
    }
}

//! The messages a failure makes late (`answer::Said`): what a failed goal
//! of arithmetic (`Counterexample`), two terms not proved equal
//! (`NotEqual`) and a judgment that does not hold (`Judged`) are made
//! from. Nothing of one is printed until its message is made, where the
//! failure is said.
//!
//! Time: O(the terms printed), when the message is made.

use luminus_checker_state::checker::Checker;
use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_names::names::At;
use luminus_rules::terms::Unknown;
use luminus_rules::{StandsFor, Value};
use luminus_structures::{Integer, Rational};

/// What the message of a failed goal of arithmetic is made from
/// (`answer::Said`): the goal, the hole that asked for it, what each
/// unknown of the problem stands for and its value in the solution, and
/// the types of the hypotheses the problem read. Nothing of it is
/// printed until the message is made.
pub struct Counterexample {
    template: Template,
    hole: Unknown,
    goal: Value,
    unknowns: Vec<StandsFor>,
    values: Vec<Rational>,
    hypotheses: Vec<Value>,
}

impl Counterexample {
    /// The counterexample a decider found: its template, the hole that
    /// asked, the goal, what each unknown of the problem stands for and
    /// its value, and the types of the hypotheses the problem read.
    pub fn new(
        template: Template,
        hole: Unknown,
        goal: Value,
        unknowns: Vec<StandsFor>,
        values: Vec<Rational>,
        hypotheses: Vec<Value>,
    ) -> Self {
        Self {
            template,
            hole,
            goal,
            unknowns,
            values,
            hypotheses,
        }
    }

    /// The types of the hypotheses the problem read.
    pub(crate) fn hypotheses(&self) -> &[Value] {
        &self.hypotheses
    }

    /// More hypotheses read, each that is not among them yet.
    pub(crate) fn read_also(&mut self, hypotheses: impl IntoIterator<Item = Value>) {
        for type_ in hypotheses {
            if !self.hypotheses.contains(&type_) {
                self.hypotheses.push(type_);
            }
        }
    }

    /// What a failed goal of arithmetic names (`language/proofs.md`,
    /// Outcomes; `language/errors.md`): the goal, what asked for it, a
    /// value of every atom, the hypotheses the problem read, and the
    /// first product the values break, in its template; and the values
    /// as a clause shows them (`values`). O(the atoms and the hypotheses
    /// read, each as a term).
    pub(crate) fn made(&self, check: &mut Checker<'_>) -> (Message, String) {
        let goal = luminus_checker_report::printer::printed(check, self.goal);
        let asked = asked_by(check, self.hole);
        let atoms = self.atoms(check);
        let shown = shown(&atoms);
        let values_named = match atoms.is_empty() {
            true => Named::Text("any values".to_owned()),
            false => Named::Record(
                atoms
                    .into_iter()
                    .map(|(atom, value)| (atom, Named::Text(value)))
                    .collect(),
            ),
        };
        let read: Vec<Named> = self
            .hypotheses
            .iter()
            .map(|&type_| {
                Named::Text(format!(
                    "`{}`",
                    luminus_checker_report::printer::printed(check, type_)
                ))
            })
            .collect();
        let hypotheses_named = match read.is_empty() {
            true => Named::Text("none".to_owned()),
            false => Named::List(read),
        };
        let message = Message::new(self.template.text())
            .with("goal", Named::Text(goal))
            .with("asked", Named::Text(asked))
            .with("values", values_named)
            .with("hypotheses", hypotheses_named)
            .with("product", Named::Text(self.product_broken()));
        (message, shown)
    }

    /// The values of the atoms, as a message that says it in a clause
    /// shows them: `, where a = 3 and b = 0`, or nothing. O(the atoms,
    /// each as a term).
    pub(crate) fn values(&self, check: &mut Checker<'_>) -> String {
        let atoms = self.atoms(check);
        shown(&atoms)
    }

    /// Each atom the problem stands for, written as a term where the walk
    /// stands, with its value in the solution: a number, `m/n` at the
    /// rational sort. A product is not an atom. O(the atoms, and each as
    /// a term).
    fn atoms(&self, check: &mut Checker<'_>) -> Vec<(String, String)> {
        let values = &self.values;
        let mut atoms = Vec::new();
        for (unknown, stands) in self.unknowns.iter().enumerate() {
            let (atom, value) = match stands {
                StandsFor::Natural(atom) | StandsFor::Fraction(atom) => {
                    (*atom, values[unknown].clone())
                }
                StandsFor::Above(atom) => (*atom, values[unknown].minus(&values[unknown + 1])),
                StandsFor::Below(_) | StandsFor::Made | StandsFor::Product(_) => continue,
            };
            atoms.push((
                luminus_checker_report::printer::printed(check, atom),
                value.to_string(),
            ));
        }
        atoms
    }

    /// The first product the values break, with the value they give it,
    /// or nothing.
    fn product_broken(&self) -> String {
        let values = &self.values;
        self.unknowns
            .iter()
            .enumerate()
            .find_map(|(unknown, stands)| {
                let StandsFor::Product(factors) = stands else {
                    return None;
                };
                let mut product = Rational::whole(Integer::ONE);
                for factor in factors {
                    product = product.times(&values[*factor as usize]);
                }
                (product != values[unknown]).then(|| {
                    let factors: Vec<String> = factors
                        .iter()
                        .map(|factor| values[*factor as usize].to_string())
                        .collect();
                    format!("{} is not {}", factors.join(" * "), values[unknown])
                })
            })
            .unwrap_or_default()
    }
}

/// Which message a counterexample says: the goal reads a `depth`
/// (LUS3006), a product of unknowns is broken by the values (LUS3008),
/// or the goal fails (LUS3001).
#[derive(Clone, Copy)]
pub enum Template {
    Depth,
    Product,
    Fails,
}

impl Template {
    pub fn code(self) -> Code {
        match self {
            Template::Depth => Code::DepthNotBelowLevel,
            Template::Product => Code::ArithmeticHoleNotDecided,
            Template::Fails => Code::ArithmeticHoleFails,
        }
    }

    pub fn section(self) -> &'static str {
        match self {
            Template::Depth => "proofs.md#depth",
            Template::Product | Template::Fails => "proofs.md#decided-arithmetic",
        }
    }

    fn text(self) -> &'static str {
        match self {
            Template::Depth => {
                "the type reaches a mask whose bound is not below the level, or one nothing in scope bounds: `{goal}`, asked for by {asked}, fails where {values}; the hypotheses read are {hypotheses}"
            }
            Template::Product => {
                "a product of numbers that are not closed is in play: `{goal}`, asked for by {asked}, read with each product as a number of its own fails where {values}, even with the facts of products, but only where {product}; the hypotheses read are {hypotheses}"
            }
            Template::Fails => {
                "`{goal}`, asked for by {asked}, does not follow from the hypotheses in scope: they hold and it does not where {values}; the hypotheses read are {hypotheses}"
            }
        }
    }
}

/// Atoms and their values in a clause: `, where a = 3 and b = 0`, or
/// nothing.
fn shown(atoms: &[(String, String)]) -> String {
    let parts: Vec<String> = atoms
        .iter()
        .map(|(atom, value)| format!("`{atom}` = {value}"))
        .collect();
    match parts.as_slice() {
        [] => String::new(),
        [one] => format!(", where {one}"),
        [rest @ .., last] => format!(", where {} and {last}", rest.join(", ")),
    }
}

/// What asked for a hole, in words (`language/errors.md`): the `_` the
/// program wrote, a binder a call leaves out, or what an operator owes.
fn asked_by(check: &mut Checker<'_>, unknown: Unknown) -> String {
    let Some(entry) = luminus_checker_state::checker::unknowns(check)
        .get(unknown)
        .cloned()
    else {
        return "the checker".to_owned();
    };
    // The place of a hole is read in its own statement.
    let written = check.here.written(entry.place);
    let operator = match written.at {
        At::Node(node) => written.statement.expression(node).operation().is_some(),
        At::Text(_) | At::First(_) | At::Before(_) => false,
    };
    match &entry.role {
        luminus_checker_state::unknowns::Purpose::Hole => "the `_` written here".to_owned(),
        luminus_checker_state::unknowns::Purpose::Binder {
            name: Some(name), ..
        } if operator => {
            format!("`{name}`, which the operator owes")
        }
        luminus_checker_state::unknowns::Purpose::Binder {
            name: Some(name), ..
        } => {
            format!("`{name}`, a binder the call leaves out")
        }
        luminus_checker_state::unknowns::Purpose::Late
        | luminus_checker_state::unknowns::Purpose::Binder { .. }
        | luminus_checker_state::unknowns::Purpose::Token { .. }
        | luminus_checker_state::unknowns::Purpose::Made
        | luminus_checker_state::unknowns::Purpose::Part
        | luminus_checker_state::unknowns::Purpose::Place { .. }
        | luminus_checker_state::unknowns::Purpose::Left
        | luminus_checker_state::unknowns::Purpose::Kind
        | luminus_checker_state::unknowns::Purpose::LoopValue { .. }
        | luminus_checker_state::unknowns::Purpose::Failed(_) => "the checker".to_owned(),
    }
}

/// What the message of two terms not proved equal is made from
/// (`answer::Said`): the two, printed only when the message is made,
/// and where they differ (`differ_at`).
pub struct NotEqual {
    left: Value,
    right: Value,
    place: Place,
}

impl NotEqual {
    /// Two terms not proved equal, and where they differ.
    pub fn new(left: Value, right: Value, place: Place) -> Self {
        Self { left, right, place }
    }

    /// The message, the two sides printed where the walk stands.
    pub(crate) fn message(&self, check: &mut Checker<'_>) -> Message {
        let left = luminus_checker_report::printer::printed(check, self.left);
        let right = luminus_checker_report::printer::printed(check, self.right);
        Message::new(
            "`{left}` and `{right}` are not proved equal by the equations in scope: they differ {place}",
        )
        .with("left", luminus_diagnostics::Value::Text(left))
        .with("right", luminus_diagnostics::Value::Text(right))
        .with("place", luminus_diagnostics::Value::Text(self.place.said()))
    }
}

/// Where the two sides of a goal not proved differ: the argument taken
/// at each head, outermost first, empty where they differ at their
/// heads; or nothing said of where.
pub struct Place(Option<Vec<usize>>);

impl Place {
    /// Nothing said of where the two sides differ.
    pub fn unsaid() -> Self {
        Self(None)
    }

    /// The two sides differ at the argument taken at each head of
    /// `path`, outermost first; at their heads where it is empty.
    pub fn along(path: Vec<usize>) -> Self {
        Self(Some(path))
    }

    /// As a message says it.
    fn said(&self) -> String {
        let Some(path) = &self.0 else {
            return String::new();
        };
        if path.is_empty() {
            return "at their heads".to_string();
        }
        let places: Vec<String> = path
            .iter()
            .rev()
            .map(|at| format!("argument {at}"))
            .collect();
        format!("at {}", places.join(" of "))
    }
}

/// What the message of a judgment that does not hold is made from
/// (`answer::Said`): its template, the type judged and the part that
/// fails, printed only when the message is made.
pub struct Judged {
    template: &'static str,
    judged: Value,
    failing: Value,
}

impl Judged {
    /// A judgment that does not hold: its template, the type judged and
    /// the part that fails.
    pub fn new(template: &'static str, judged: Value, failing: Value) -> Self {
        Self {
            template,
            judged,
            failing,
        }
    }

    /// The message, the type and the part printed where the walk stands.
    pub(crate) fn message(&self, check: &mut Checker<'_>) -> Message {
        let type_ = luminus_checker_report::printer::printed(check, self.judged);
        let part = luminus_checker_report::printer::printed(check, self.failing);
        Message::new(self.template)
            .with("type", luminus_diagnostics::Value::Text(type_))
            .with("part", luminus_diagnostics::Value::Text(part))
    }
}

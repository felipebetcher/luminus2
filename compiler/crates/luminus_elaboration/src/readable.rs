//! What the elaborator's data are, written for a person: what the trace
//! of a run shows of them (`luminus_machine`, `trace.rs`). A place is
//! the name its statement writes, the byte its node starts at and the
//! node's text; a value of the store that grows is its term, written as
//! the language writes it as far as the names allow; a hole's description
//! is what it stands for and where; a refusal is the fault it carries, as
//! the checker describes it.
//!
//! A term is written with each binder by its name, a member of this file
//! by the name its statement gives it, an imported member as the file
//! writes it (`Program::member_written`) or else by its module and its
//! number, and a hole `?n`. A variable
//! bound outside the term is written `#i`, its index. Nothing here is
//! read by a rule: it changes no answer.
//!
//! Time: each node of a term once, at most `NODES` of them; a place, the
//! node's text up to `SNIPPET` characters.

use std::fmt::Write as _;

use luminus_checker::{SolutionNode, Solved};
use luminus_rules::{Hole, Place, Refusal};
use luminus_terms::{Form, GrowingTerms, Kinded, SequenceStatement, Target, Term};

use crate::Elaborating;
use crate::frame::Laying;
use crate::holes::{HoleDescription, Stands};

/// The most nodes of a term written; past them, `…`.
const NODES: u32 = 200;

/// The most characters of a node's text written for its place.
const SNIPPET: usize = 48;

impl Elaborating<'_> {
    /// `place`: the name its statement gives, the byte its node starts
    /// at, and the node's text, on one line.
    pub(crate) fn write_place(&self, place: Place, out: &mut String) {
        let Some(statement) = self.syntax.statements.get(place.statement as usize) else {
            let _ = write!(out, "statement {}", place.statement);
            return;
        };
        let name = crate::frame::name_given(*statement).unwrap_or("a statement");
        let Some(node) = luminus_syntax::Node::from_word(place.node) else {
            out.push_str(name);
            return;
        };
        let start = statement.node_bytes(node).start;
        let mut text = String::new();
        for word in statement.node_text(node).split_whitespace() {
            if !text.is_empty() {
                text.push(' ');
            }
            text.push_str(word);
            if text.chars().count() > SNIPPET {
                text = text.chars().take(SNIPPET).collect();
                text.push('…');
                break;
            }
        }
        let _ = write!(out, "{name} byte {start} `{text}`");
    }

    /// `refusal`: the fault it carries, described, or the refusal itself.
    pub(crate) fn write_refusal(&self, refusal: Refusal, out: &mut String) {
        match self.world.fault_of(refusal) {
            Some(fault) => out.push_str(&self.world.describe(fault)),
            None => match refusal {
                Refusal::TakenBack(_) => out.push_str("taken back"),
                Refusal::Data(_) => out.push_str("refused with data no fault holds"),
            },
        }
    }

    /// A value of a hole, as the language writes it.
    pub(crate) fn write_solved(&self, solved: Solved, out: &mut String) {
        let terms = self.world.growing();
        let mut writer = TermWriter {
            world: self,
            terms,
            names: Vec::new(),
            out,
            nodes: NODES,
        };
        match self.world.solution_written(solved) {
            SolutionNode::Hole(hole) => writer.hole(hole),
            SolutionNode::Scoped(term, _)
            | SolutionNode::Rebuilt(term, _)
            | SolutionNode::Bound(term, _) => writer.term(term),
            // `solution_written` reads a value compared whole as what it
            // holds, which is never another
            SolutionNode::Whole(_) => writer.out.push_str("a value compared whole"),
            SolutionNode::Kind(kind) => {
                let _ = write!(writer.out, "{kind:?}");
            }
            SolutionNode::Said(said) => {
                let _ = write!(writer.out, "where a type is written, as said: {said:?}");
            }
            SolutionNode::KindAt(name) => {
                let _ = write!(writer.out, "the kind at {name:?}");
            }
        }
    }

    /// What a hole's maker said: what it stands for, its type's hole, and
    /// where it stands.
    pub(crate) fn write_description(&self, description: HoleDescription, out: &mut String) {
        self.write_stands(description.stands, out);
        if let Some(type_) = description.type_ {
            let _ = write!(out, ", of the type {type_:?}");
        }
        if let Some(at) = description.at {
            out.push_str(" @ ");
            self.write_place(at, out);
        }
    }

    /// What a hole stands for, down the chain of what it is the type of
    /// or was pruned from: a loop over the chain.
    fn write_stands(&self, mut stands: Stands, out: &mut String) {
        loop {
            let (said, next) = match stands {
                Stands::PrunedFrom(from) => ("pruned from ", from),
                Stands::TypeOf(of) => ("the type of ", of),
                Stands::Unwritten { of, .. } => ("the type not written of ", of),
                _ => break,
            };
            out.push_str(said);
            stands = *self.stands.get(next);
        }
        let _ = match stands {
            Stands::Node { reading, .. } => write!(out, "the node, read {reading:?}"),
            Stands::LeftOut { left, .. } => write!(out, "what is left out, {left:?}"),
            Stands::Kind { of, .. } => write!(out, "the kind of a {of:?}"),
            Stands::Part { of, index, .. } => write!(out, "the part {index} of {of:?}"),
            other => write!(out, "{other:?}"),
        };
    }
}

/// A term of the store that grows, written once, node by node.
struct TermWriter<'a, 'b> {
    world: &'a Elaborating<'b>,
    terms: &'a GrowingTerms<Hole>,
    /// The names of the binders around the node written, innermost last.
    names: Vec<String>,
    out: &'a mut String,
    /// The nodes left to write.
    nodes: u32,
}

impl TermWriter<'_, '_> {
    fn hole(&mut self, hole: Hole) {
        let _ = write!(self.out, "{hole:?}");
    }

    fn name(&self, name: Option<luminus_terms::Name>) -> String {
        name.map_or_else(|| "_".to_owned(), |name| self.terms.text(name).to_owned())
    }

    fn list(&mut self, terms: impl Iterator<Item = Term>) {
        for (index, term) in terms.enumerate() {
            if index > 0 {
                self.out.push_str(", ");
            }
            self.term(term);
        }
    }

    /// Binders `(x: T, …)`, each named for what comes after it.
    fn binders(&mut self, binders: luminus_terms::Binders<'_>) {
        self.out.push('(');
        for index in 0..binders.len() {
            let binder = binders.get(index);
            if index > 0 {
                self.out.push_str(", ");
            }
            let name = self.name(binder.name);
            let _ = write!(self.out, "{name}: ");
            self.term(binder.type_);
            self.names.push(name);
        }
        self.out.push(')');
    }

    fn mention(&mut self, target: Target) {
        let syntax = self.world.syntax;
        let written = match target {
            Target::Own(member) => syntax.frame.members.get(member.index()).and_then(|laid| {
                let statement = syntax.statements.get(laid.statement as usize)?;
                match laid.kind {
                    Laying::Constructor { node, .. } => Some(format!(
                        ".{}",
                        statement.token_text(statement.first_token(node))
                    )),
                    _ => crate::frame::name_given(*statement).map(str::to_owned),
                }
            }),
            Target::Imported(import) => {
                let (block, member) = self.terms.imported(import);
                syntax
                    .program
                    .member_written(syntax.names, block, member)
                    .or_else(|| {
                        let module = syntax
                            .program
                            .home(std::sync::Arc::as_ptr(block) as usize)
                            .map_or("this file", |module| module.name());
                        Some(format!("{module}/{}", member.index()))
                    })
            }
        };
        match written {
            Some(written) => self.out.push_str(&written),
            None => {
                let _ = write!(self.out, "{target:?}");
            }
        }
    }

    fn term(&mut self, term: Term) {
        if self.nodes == 0 {
            self.out.push('…');
            return;
        }
        self.nodes -= 1;
        let around = self.names.len();
        match self.terms.form(term) {
            Form::Variable(index) => {
                match around.checked_sub(1 + index as usize) {
                    Some(at) => self.out.push_str(&self.names[at].clone()),
                    None => {
                        let _ = write!(self.out, "#{index}");
                    }
                };
            }
            Form::Mention(target, _) => self.mention(target),
            Form::Sort(class, _) => {
                let _ = match class {
                    Some(class) => write!(self.out, "Type({class:?})"),
                    None => write!(self.out, "Type"),
                };
            }
            Form::FunctionType {
                kind,
                binders,
                result,
            } => {
                if let Kinded::Waits(hole) = kind {
                    let _ = write!(self.out, "[{hole:?}] ");
                }
                self.binders(binders);
                self.out.push_str(" -> ");
                self.term(result);
            }
            Form::Function { binders, body, .. } => {
                self.out.push_str("fn");
                self.binders(binders);
                self.out.push_str(" => ");
                self.term(body);
            }
            Form::Application {
                function,
                arguments,
            } => {
                self.term(function);
                self.out.push('(');
                self.list(arguments.iter());
                self.out.push(')');
            }
            Form::Match {
                scrutinee,
                branches,
                default,
                ..
            } => {
                self.out.push_str("match ");
                self.term(scrutinee);
                self.out.push_str(" { ");
                for (number, branch) in branches.iter() {
                    let form = self.terms.branch_form(branch);
                    let _ = write!(self.out, "#{number}(");
                    for index in 0..form.names.len() {
                        let name = self.name(form.names.get(index));
                        if index > 0 {
                            self.out.push_str(", ");
                        }
                        self.out.push_str(&name);
                        self.names.push(name);
                    }
                    self.out.push_str(") => ");
                    self.term(form.body);
                    self.names.truncate(around);
                    self.out.push_str("; ");
                }
                if let Some(branch) = default {
                    self.out.push_str("_ => ");
                    self.term(self.terms.branch_form(branch).body);
                    self.out.push_str("; ");
                }
                self.out.push('}');
            }
            Form::Sequence { statements, result } => {
                self.out.push_str("{ ");
                for statement in statements.iter() {
                    match statement {
                        SequenceStatement::Bind { name, value, .. } => {
                            let name = self.name(name);
                            let _ = write!(self.out, "let {name} = ");
                            self.term(value);
                            self.names.push(name);
                        }
                        SequenceStatement::Open { value, names } => {
                            self.out.push_str("let (");
                            for index in 0..names.len() {
                                let name = self.name(names.get(index));
                                if index > 0 {
                                    self.out.push_str(", ");
                                }
                                self.out.push_str(&name);
                                self.names.push(name);
                            }
                            self.out.push_str(") = ");
                            self.term(value);
                        }
                        other => {
                            let _ = write!(self.out, "{} names", other.slots());
                            for _ in 0..other.slots() {
                                self.names.push("_".to_owned());
                            }
                        }
                    }
                    self.out.push_str("; ");
                }
                self.term(result);
                self.out.push_str(" }");
            }
            Form::TupleType { binders } => {
                self.out.push_str("tuple");
                self.binders(binders);
            }
            Form::Tuple { fields } => {
                self.out.push('(');
                self.list(fields.iter());
                self.out.push(')');
            }
            Form::Projection { value, field } => {
                self.term(value);
                let _ = write!(self.out, ".{field}");
            }
            Form::Field { at, field, .. } => {
                self.out.push('&');
                self.term(at);
                let _ = write!(self.out, ".{field}");
            }
            Form::Number {
                negative,
                magnitude,
                ..
            } => {
                let sign = if negative { "-" } else { "" };
                let _ = write!(
                    self.out,
                    "{sign}{}",
                    luminus_structures::natural::to_decimal(magnitude)
                );
            }
            Form::Offset { by, rest, .. } => {
                self.term(rest);
                let _ = write!(
                    self.out,
                    " + {}",
                    luminus_structures::natural::to_decimal(by)
                );
            }
            Form::List { items, .. } => {
                self.out.push('[');
                self.list(items.iter());
                self.out.push(']');
            }
            Form::Array {
                items, repeated, ..
            } => {
                self.out.push_str(if repeated {
                    "array[repeated "
                } else {
                    "array["
                });
                self.list(items.iter());
                self.out.push(']');
            }
            Form::Unknown { unknown, .. } => self.hole(unknown),
            Form::Cut { access, pieces } => self.call("cut", &[access, pieces]),
            Form::Mend { shell, .. } => self.call("mend", &[shell]),
            Form::Cast { value, to, .. } => self.call("cast", &[value, to]),
            Form::Decided { goal, .. } => self.call("decided", &[goal]),
            Form::Ap { left, right, .. } => self.call("ap", &[left, right]),
            Form::Sized { cells, .. } => self.call("sized", &[cells]),
        }
        self.names.truncate(around);
    }

    /// A form the checker writes, as a call of its name.
    fn call(&mut self, name: &str, parts: &[Term]) {
        let _ = write!(self.out, "{name}(");
        self.list(parts.iter().copied());
        self.out.push(')');
    }
}

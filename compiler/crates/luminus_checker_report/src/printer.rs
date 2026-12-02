//! The printer: a core term written as the source would write it, so that
//! it resolves where the error stands (`language/errors.md`, Terms).
//!
//! The walk reads a term of a builder or of a frozen block one form at a
//! time (`Read`) and writes text. What the term does not say is asked of
//! a `Naming`: how a mention is written where the error stands (a name
//! bare, behind a module the file binds, or behind the module's whole
//! path), whether it is a constructor and of which type, which binders of
//! its type a call leaves out, and whether an operator stands for its
//! call; and the name of a local by the level of its binder.
//!
//! A call writes the arguments of the binders the source writes, in
//! order, and leaves out those of a binder declared `= _` (`language/
//! syntax.md`, Messages). A call of the function of an operator on two
//! written operands is the operator, its operands in `{ }` where one is
//! itself an operator. A constructor is `.name` where the term around it
//! gives its type, as an argument or a field, and has its type before
//! the dot where it stands alone. A number is its digits. An unknown
//! solved is its solution, and one not solved is `_`. A term that only
//! checks bound with its type where the rules infer, `{ _: T = e; _ }`
//! (`luminus_terms`, `inferable.rs`), is `e`, which the source wrote
//! there. A binder an inner
//! one of the same name hides is written with `✝`. A proof the
//! checker decided is `_`, and a cast its value. `luminus dump core`
//! writes in the mode `Mode::Core`: every call by its name and every
//! constructor with its type before the dot.
//!
//! A field read off a value is written by its name, and the branch of a
//! `match` by the name of its constructor, where the type of the value is
//! at hand (`type_at_hand`): a binder of the term, which states its type;
//! a binder of the scope around it, whose type the naming reads; or a
//! call or a mention of a member, by the result of its declared type.
//! Elsewhere, as off a field of a field, the term does not say the type,
//! and the field is written by its number, `value.0`, and the branch by
//! the number of its constructor.
//!
//! The walk is a loop over a stack of work of its own, so a term nests no
//! deeper on the thread for its depth. Time: O(the size of the term as a
//! tree, and what each mention costs its `Naming`). Space: the stack and
//! the text.

use std::sync::Arc;

use luminus_diagnostics::{Message, Value as DataValue};
use luminus_rules::terms::{
    Binder, BinderLevel, Block, Case, Class, ConstructorNumber, Declaration, Default, Depth, Ends,
    Form, Index, Inside, Kind, Kinded, Member, Named, Opened, Primitive, Read, SequenceStatement,
    Target, Term, Unknown,
};
use luminus_rules::{Arguments, Check, Judged, Reads, Shape, Sign, Value, Wrong};

use luminus_checker_state::checker::{Checker, Stopping};
use luminus_names::operations::FUNCTIONS;
use luminus_names::role_table::Role;
use luminus_structures::Set;

/// A check a message is written over (`Reads`): the one in work, or one
/// that ended (`Judged`), whose walk is done.
pub trait Says<'s>: Reads<'s> + Sized {
    /// The names of the fields and the constructors of each binder of
    /// the scope a term reads a field of or takes apart (`local_names`).
    fn local_names(check: &mut Checker<'s, Self>, term: Term) -> Vec<(BinderLevel, LocalNames)>;
}

impl<'s> Says<'s> for Check<'s> {
    fn local_names(check: &mut Checker<'s, Self>, term: Term) -> Vec<(BinderLevel, LocalNames)> {
        local_names(check, term)
    }
}

/// Where a block ended no binder is open.
impl<'s> Says<'s> for Judged<'s> {
    fn local_names(_: &mut Checker<'s, Self>, _: Term) -> Vec<(BinderLevel, LocalNames)> {
        Vec::new()
    }
}

/// A result read for the words of a message alone, which decide nothing
/// of the program: what waits or is refused is not worded, and the
/// message says less. The one reading that drops a wait whole, and so
/// private to this crate, which only says (`luminus_checker_state`,
/// `Reading`). Time: O(1).
pub(crate) trait Worded<T> {
    fn worded(self) -> Option<T>;
}

impl<T, E> Worded<T> for Result<T, E> {
    #[expect(
        clippy::disallowed_methods,
        reason = "the one place a message drops what it cannot word"
    )]
    fn worded(self) -> Option<T> {
        self.ok()
    }
}

/// How a mention is written where the error stands.
pub(crate) struct Mentioned {
    /// The name as it resolves: `x`, `memory.Access`,
    /// `std.memory.Access`. A constructor's own name, with no dot.
    pub(crate) name: String,
    /// Where it is a constructor: its type as it resolves. A constructor
    /// with no name has an empty `name`.
    pub(crate) constructor_of: Option<String>,
    /// Where it is a constructor, how many of its first binders are the
    /// parameters of its type: a message leaves them out, as the term
    /// around gives them, and the core writes them after the type.
    pub(crate) parameters: usize,
    /// For each binder of its type, whether a call leaves it out, and its
    /// name.
    pub(crate) binders: Vec<(bool, Option<String>)>,
    /// The operator that stands for a call of it on two operands.
    pub(crate) operator: Option<&'static str>,
}

/// What the walk asks of whoever holds the names.
pub(crate) trait Naming {
    fn mention(&self, target: Target) -> Mentioned;
    /// The name of the binder at a level of the scope the term is read in.
    fn local(&self, level: BinderLevel) -> Option<String>;
    /// The names of the fields of a record, by where its type is read.
    fn fields(&self, of: FieldsOf) -> Option<Vec<Option<String>>>;
    /// The names of the constructors of a `type`, by their numbers, by
    /// where the type is read.
    fn constructors(&self, of: FieldsOf) -> Option<Vec<Option<String>>>;
}

/// Where the type of a value is at hand: written in the term, at a
/// binder the walk is under, or where the naming reads it.
#[derive(Clone, Copy)]
enum TypeAtHand {
    Written(Term),
    Read(FieldsOf),
}

/// Where the type of a record whose field is read is found.
#[derive(Clone, Copy)]
pub(crate) enum FieldsOf {
    /// A binder of the scope around the term.
    Local(BinderLevel),
    /// The record the `Pointer` a binder of the scope holds points to,
    /// whose field an address of a field names.
    Pointed(BinderLevel),
    /// The result of the function a member is declared to be.
    Result(Target),
    /// A `type` of one constructor, at any arguments.
    Former(Target),
}

/// How much the printer writes.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Mode {
    /// As a message writes a term: operators, constructors bare where
    /// the term around gives their type, binders left out.
    Message,
    /// As `luminus dump core` writes it: every call by its name and every
    /// argument, every constructor with its type.
    Core,
}

/// A piece of work of the walk.
enum Work {
    Term(Term, Around),
    Text(&'static str),
    Owned(String),
    /// A binder's name comes into scope.
    Bind(Option<String>),
    /// A binder's name comes into scope, with its type.
    BindTyped(Option<String>, Term),
    /// The names of so many binders leave the scope.
    Unbind(u32),
    /// The innermost names leave the scope for a while, and come back:
    /// a solution of an unknown is under fewer binders than its mention.
    Hide(u32),
    Restore,
}

/// What stands around a term.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Around {
    /// Nothing gives its type: a constructor writes it.
    Alone,
    /// An argument, a field or an item: a constructor is bare.
    Given,
    /// An operand of an operator of a level, on its right or not: an
    /// operator that binds less, or as much on the right or among
    /// comparisons, is grouped (`language/syntax.md`, Grammar).
    Operand { level: u8, right: bool },
}

/// The term written as text. `outside` is the binders of the scope that
/// stand around it; `solution` gives the solution of an unknown.
pub(crate) fn print<R: Read>(
    terms: &R,
    naming: &dyn Naming,
    outside: Depth,
    solution: &dyn Fn(R::Unknown) -> Option<Term>,
    term: Term,
    mode: Mode,
) -> String {
    let mut printer = Printer {
        terms,
        naming,
        mode,
        opened: Opened::new(outside),
        out: String::new(),
    };
    let mut work = vec![Work::Term(term, Around::Alone)];
    while let Some(next) = work.pop() {
        printer.step(next, solution, &mut work);
    }
    printer.out
}

struct Printer<'a, R: Read> {
    terms: &'a R,
    naming: &'a dyn Naming,
    mode: Mode,
    /// The names of the binders of the term in scope, each with its type
    /// where the term states it, under the binders of the scope around.
    opened: Opened<(Option<String>, Option<Term>)>,
    out: String,
}

impl<R: Read> Printer<'_, R> {
    /// Does one piece of work, and pushes what it leads to, the first
    /// last.
    fn step(
        &mut self,
        next: Work,
        solution: &dyn Fn(R::Unknown) -> Option<Term>,
        work: &mut Vec<Work>,
    ) {
        match next {
            Work::Text(text) => self.out.push_str(text),
            Work::Owned(text) => self.out.push_str(&text),
            Work::Bind(name) => self.opened.open((name, None)),
            Work::BindTyped(name, type_) => self.opened.open((name, Some(type_))),
            Work::Unbind(count) => self.opened.close(count as usize),
            Work::Hide(under) => self.opened.hide(under),
            Work::Restore => self.opened.show(),
            Work::Term(term, around) => {
                let mut then = Vec::new();
                self.term(term, around, solution, &mut then);
                work.extend(then.into_iter().rev());
            }
        }
    }

    /// The name of a variable.
    fn variable(&self, index: Index) -> String {
        let name = match self.opened.named(index) {
            Named::Opened((name, _)) => name.clone(),
            Named::Outside(level) => self.naming.local(level),
            Named::Unbound => None,
        };
        name.unwrap_or_else(|| "_".to_owned())
    }

    /// The work that writes one term, in order.
    fn term(
        &mut self,
        term: Term,
        around: Around,
        solution: &dyn Fn(R::Unknown) -> Option<Term>,
        then: &mut Vec<Work>,
    ) {
        match self.terms.form(term) {
            Form::Variable(index) => then.push(Work::Owned(self.variable(index))),
            Form::Unknown { unknown, under } => match solution(unknown) {
                Some(solved) => {
                    then.push(Work::Hide(under));
                    then.push(Work::Term(solved, around));
                    then.push(Work::Restore);
                }
                None => then.push(Work::Text("_")),
            },
            Form::Mention(target, _) => {
                let mentioned = self.naming.mention(target);
                then.push(Work::Owned(self.constructor_or_name(&mentioned, around)));
            }
            Form::Sort(class, site) => {
                // A sort with no site is at the lowest level.
                if site.is_none() {
                    then.push(Work::Text("lowest "));
                }
                then.push(Work::Text(class_word(class)));
                then.push(Work::Text("Type"));
            }
            Form::FunctionType {
                kind,
                binders,
                result,
            } => {
                then.push(Work::Text(kind_word(kind)));
                self.binders(binders.len(), |index| binders.get(index), then);
                then.push(Work::Text(" -> "));
                if matches!(kind, Kinded::Is(Kind::Checked)) {
                    then.push(Work::Text("constant "));
                }
                then.push(Work::Term(result, Around::Alone));
                then.push(Work::Unbind(binders.len() as u32));
            }
            Form::Function {
                kind,
                binders,
                body,
            } => {
                then.push(Work::Text(kind_word(kind)));
                self.binders(binders.len(), |index| binders.get(index), then);
                then.push(Work::Text(" { "));
                then.push(Work::Term(body, Around::Alone));
                then.push(Work::Text(" }"));
                then.push(Work::Unbind(binders.len() as u32));
            }
            Form::Application {
                function,
                arguments,
            } => {
                let arguments: Vec<Term> = arguments.iter().collect();
                self.application(function.term(), &arguments, around, then);
            }
            Form::Sequence {
                statements,
                result: Some(result),
            } if let Some(value) = self.annotated(statements.iter(), result) => {
                then.push(Work::Term(value, around));
            }
            Form::Sequence {
                statements,
                result: Some(result),
            } => {
                then.push(Work::Text("{ "));
                let mut bound = 0;
                for statement in statements.iter() {
                    bound += self.statement(statement, then);
                }
                then.push(Work::Term(result, Around::Alone));
                then.push(Work::Unbind(bound));
                then.push(Work::Text(" }"));
            }
            // A `match`: the one case with no rest.
            Form::Sequence {
                statements,
                result: None,
            } => {
                for statement in statements.iter() {
                    self.statement(statement, then);
                }
            }
            Form::TupleType { binders } => {
                self.binders(binders.len(), |index| binders.get(index), then);
                then.push(Work::Unbind(binders.len() as u32));
            }
            Form::Tuple { fields } => {
                then.push(Work::Text("("));
                self.list(fields.iter(), then);
                then.push(Work::Text(")"));
            }
            Form::Projection { value, field } => {
                let name = self.field_name(value.term(), field);
                then.push(Work::Term(value.term(), Around::Given));
                then.push(Work::Owned(format!(".{name}")));
            }
            Form::Primitive { primitive, .. } => match primitive {
                Primitive::FieldAddress { field, address, .. } => {
                    let name = self.pointed_field_name(address.term(), field);
                    then.push(Work::Term(address.term(), Around::Given));
                    then.push(Work::Owned(format!(".{name}.pointer")));
                }
                // The instance a cut is through is found, not written.
                Primitive::Cut { access: token } | Primitive::CutThrough { token, .. } => {
                    then.push(Work::Text("cut("));
                    then.push(Work::Term(token.term(), Around::Given));
                    then.push(Work::Text(")"));
                }
                Primitive::Mend { .. } | Primitive::MendThrough { .. } => {
                    let mut parts = Vec::new();
                    primitive.parts(|part| parts.push(part));
                    then.push(Work::Text("mend("));
                    self.list(parts.into_iter(), then);
                    then.push(Work::Text(")"));
                }
                Primitive::Array { items, .. } => {
                    then.push(Work::Text("["));
                    self.list(items.iter(), then);
                    then.push(Work::Text("]"));
                }
                Primitive::RepeatedArray { item, .. } => {
                    then.push(Work::Text("["));
                    self.list(std::iter::once(item), then);
                    then.push(Work::Text("; ..."));
                    then.push(Work::Text("]"));
                }
                // A view is the address it views, as the source writes it.
                Primitive::Sized { cells: shown, .. } | Primitive::View { address: shown, .. } => {
                    then.push(Work::Term(shown.term(), around));
                }
                Primitive::Viewed { token, .. } => {
                    then.push(Work::Text("viewed("));
                    then.push(Work::Term(token.term(), Around::Given));
                    then.push(Work::Text(")"));
                }
                // The value in a cell a `match` on its address reads.
                Primitive::Tag { value, .. } => then.push(Work::Term(value.term(), around)),
            },
            Form::Cast { value, .. } => then.push(Work::Term(value, around)),
            Form::Decided { .. } | Form::Ap { .. } => then.push(Work::Text("_")),
            Form::Number {
                negative,
                magnitude,
                ..
            } => {
                let digits = luminus_structures::natural::to_decimal(magnitude);
                then.push(Work::Owned(if negative {
                    format!("-{digits}")
                } else {
                    digits
                }));
            }
            Form::Offset { by, rest, .. } => {
                then.push(Work::Term(
                    rest,
                    Around::Operand {
                        level: 1,
                        right: false,
                    },
                ));
                then.push(Work::Owned(format!(
                    " + {}",
                    luminus_structures::natural::to_decimal(by)
                )));
            }
            Form::List { items, .. } => {
                then.push(Work::Text("["));
                self.list(items.iter(), then);
                then.push(Work::Text("]"));
            }
        }
    }

    fn text(&self, name: luminus_rules::terms::Name) -> String {
        self.terms.text(name).to_owned()
    }

    /// A mention standing alone, not called.
    fn constructor_or_name(&self, mentioned: &Mentioned, around: Around) -> String {
        match &mentioned.constructor_of {
            Some(type_) if around == Around::Alone || self.mode == Mode::Core => {
                format!("{type_}.{}", mentioned.name)
            }
            Some(_) => format!(".{}", mentioned.name),
            None => mentioned.name.clone(),
        }
    }

    /// `(name: T = default, ...)`, each binder in scope for those after
    /// it; the caller takes them out of scope.
    fn binders(&self, count: usize, binder: impl Fn(usize) -> Binder, then: &mut Vec<Work>) {
        then.push(Work::Text("("));
        for index in 0..count {
            let binder = binder(index);
            let name = binder.name.map(|name| self.text(name));
            if index > 0 {
                then.push(Work::Text(", "));
            }
            if let Some(name) = &name {
                then.push(Work::Owned(format!("{name}: ")));
            }
            then.push(Work::Text(class_word(binder.mark)));
            if binder.constant {
                then.push(Work::Text("constant "));
            }
            then.push(Work::Term(binder.type_, Around::Alone));
            match binder.default {
                Default::Written => {}
                Default::Found => then.push(Work::Text(" = _")),
                Default::Given(default) => {
                    then.push(Work::Text(" = "));
                    then.push(Work::Term(default, Around::Given));
                }
            }
            then.push(Work::BindTyped(name, binder.type_));
        }
        then.push(Work::Text(")"));
    }

    /// The name of a field of a record: read off the type the term states
    /// of a binder, or the result its callee is declared with, or asked
    /// of the scope for a binder around the term; its number where none
    /// says it.
    fn field_name(&self, value: Term, field: u32) -> String {
        let fields = match self.type_at_hand(value) {
            Some(TypeAtHand::Written(type_)) => self.fields_of_type(type_),
            Some(TypeAtHand::Read(of)) => self.naming.fields(of),
            None => None,
        };
        fields
            .and_then(|fields| fields.get(field as usize).cloned().flatten())
            .unwrap_or_else(|| field.to_string())
    }

    /// The name of a field of the record an address points to, by its
    /// number where the record is not at hand: of a binder of the scope,
    /// or of a field address, whose type is written.
    fn pointed_field_name(&self, at: Term, field: u32) -> String {
        let fields = match self.terms.form(at) {
            Form::Variable(index) => match self.opened.named(index) {
                Named::Outside(level) => self.naming.fields(FieldsOf::Pointed(level)),
                Named::Opened(_) | Named::Unbound => None,
            },
            Form::Primitive {
                type_,
                primitive: Primitive::FieldAddress { .. } | Primitive::View { .. },
            } => match self.terms.form(type_) {
                Form::Application { arguments, .. } if arguments.len() == 1 => {
                    self.fields_of_type(arguments.get(0))
                }
                Form::Variable(_)
                | Form::Mention(..)
                | Form::Sort(..)
                | Form::FunctionType { .. }
                | Form::Function { .. }
                | Form::Application { .. }
                | Form::Sequence { .. }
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
            },
            Form::Mention(..)
            | Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::Function { .. }
            | Form::Application { .. }
            | Form::Sequence { .. }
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
        fields
            .and_then(|fields| fields.get(field as usize).cloned().flatten())
            .unwrap_or_else(|| field.to_string())
    }

    /// The names of the constructors of the type of a value, by their
    /// numbers, where its type is at hand.
    fn constructor_names(&self, value: Term) -> Vec<Option<String>> {
        let of = match self.type_at_hand(value) {
            Some(TypeAtHand::Written(type_)) => self.head(type_).map(FieldsOf::Former),
            Some(TypeAtHand::Read(of)) => Some(of),
            None => None,
        };
        of.and_then(|of| self.naming.constructors(of))
            .unwrap_or_default()
    }

    /// Where the type of a value is at hand (the top of the module).
    fn type_at_hand(&self, value: Term) -> Option<TypeAtHand> {
        match self.terms.form(value) {
            Form::Variable(index) => match self.opened.named(index) {
                Named::Opened((_, type_)) => type_.map(TypeAtHand::Written),
                Named::Outside(level) => Some(TypeAtHand::Read(FieldsOf::Local(level))),
                Named::Unbound => None,
            },
            Form::Application { function, .. } => match self.terms.form(function.term()) {
                Form::Mention(target, _) => Some(TypeAtHand::Read(FieldsOf::Result(target))),
                Form::Variable(_)
                | Form::Sort(..)
                | Form::FunctionType { .. }
                | Form::Function { .. }
                | Form::Application { .. }
                | Form::Sequence { .. }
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
            },
            Form::Mention(target, _) => Some(TypeAtHand::Read(FieldsOf::Result(target))),
            Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::Function { .. }
            | Form::Sequence { .. }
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
        }
    }

    /// The member at the head of a type written in the term.
    fn head(&self, type_: Term) -> Option<Target> {
        let head = match self.terms.form(type_) {
            Form::Application { function, .. } => function.term(),
            Form::Variable(_)
            | Form::Mention(..)
            | Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::Function { .. }
            | Form::Sequence { .. }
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
            | Form::Unknown { .. } => type_,
        };
        match self.terms.form(head) {
            Form::Mention(target, _) => Some(target),
            Form::Variable(_)
            | Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::Function { .. }
            | Form::Application { .. }
            | Form::Sequence { .. }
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
        }
    }

    /// The names of the fields of a type the term states: a tuple type's
    /// binders, or a `type` of one constructor at its head.
    fn fields_of_type(&self, type_: Term) -> Option<Vec<Option<String>>> {
        let head = match self.terms.form(type_) {
            Form::TupleType { binders } => {
                return Some(
                    (0..binders.len())
                        .map(|index| binders.get(index).name.map(|name| self.text(name)))
                        .collect(),
                );
            }
            Form::Application { function, .. } => function.term(),
            Form::Variable(_)
            | Form::Mention(..)
            | Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::Function { .. }
            | Form::Sequence { .. }
            | Form::Tuple { .. }
            | Form::Projection { .. }
            | Form::Primitive { .. }
            | Form::Cast { .. }
            | Form::Decided { .. }
            | Form::Ap { .. }
            | Form::Number { .. }
            | Form::Offset { .. }
            | Form::List { .. }
            | Form::Unknown { .. } => type_,
        };
        match self.terms.form(head) {
            Form::Mention(target, _) => self.naming.fields(FieldsOf::Former(target)),
            Form::Variable(_)
            | Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::Function { .. }
            | Form::Application { .. }
            | Form::Sequence { .. }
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
        }
    }

    /// Terms separated by `, `, each with its type given around it.
    fn list(&self, terms: impl Iterator<Item = Term>, then: &mut Vec<Work>) {
        for (index, term) in terms.enumerate() {
            if index > 0 {
                then.push(Work::Text(", "));
            }
            then.push(Work::Term(term, Around::Given));
        }
    }

    /// A call: the operator, the constructor or the function, then the
    /// arguments the source writes.
    fn application(
        &self,
        function: Term,
        arguments: &[Term],
        around: Around,
        then: &mut Vec<Work>,
    ) {
        let Form::Mention(target, _) = self.terms.form(function) else {
            then.push(Work::Term(function, Around::Given));
            then.push(Work::Text("("));
            self.list(arguments.iter().copied(), then);
            then.push(Work::Text(")"));
            return;
        };
        let mentioned = self.naming.mention(target);
        if self.mode == Mode::Core
            && let Some(type_) = &mentioned.constructor_of
        {
            // `Type(parameters).name(fields)`.
            let parameters = mentioned.parameters.min(arguments.len());
            then.push(Work::Owned(type_.clone()));
            if parameters > 0 {
                then.push(Work::Text("("));
                self.list(arguments[..parameters].iter().copied(), then);
                then.push(Work::Text(")"));
            }
            then.push(Work::Owned(format!(".{}", mentioned.name)));
            if parameters < arguments.len() {
                then.push(Work::Text("("));
                self.list(arguments[parameters..].iter().copied(), then);
                then.push(Work::Text(")"));
            }
            return;
        }
        let written: Vec<Term> = arguments
            .iter()
            .enumerate()
            .filter(|(index, _)| {
                self.mode == Mode::Core
                    || *index >= mentioned.parameters
                        && !mentioned
                            .binders
                            .get(*index)
                            .is_some_and(|(left_out, _)| *left_out)
            })
            .map(|(_, argument)| *argument)
            .collect();
        if self.mode == Mode::Message
            && let (Some(operator), [left, right]) = (mentioned.operator, written.as_slice())
        {
            let level = level_of(operator);
            let grouped = match around {
                Around::Operand {
                    level: outer,
                    right,
                } => level < outer || level == outer && (right || level == 0),
                Around::Alone | Around::Given => false,
            };
            if grouped {
                then.push(Work::Text("{ "));
            }
            then.push(Work::Term(
                *left,
                Around::Operand {
                    level,
                    right: false,
                },
            ));
            then.push(Work::Owned(format!(" {operator} ")));
            then.push(Work::Term(*right, Around::Operand { level, right: true }));
            if grouped {
                then.push(Work::Text(" }"));
            }
            return;
        }
        then.push(Work::Owned(self.constructor_or_name(&mentioned, around)));
        if written.is_empty() && mentioned.constructor_of.is_some() {
            return;
        }
        then.push(Work::Text("("));
        self.list(written.into_iter(), then);
        then.push(Work::Text(")"));
    }

    /// The work that writes one statement of a sequence, and how many
    /// names it brings into scope for those after it.
    /// The term a sequence binds with its type, where the sequence is the
    /// one way a term that only checks stands where the rules infer
    /// (`TermBuilder::bound_with_type`): one statement that binds it to no
    /// name, at no mark, and gives that name. O(1) beside reading its
    /// class.
    fn annotated<'t>(
        &self,
        mut each: impl Iterator<Item = SequenceStatement<'t>>,
        result: Term,
    ) -> Option<Term> {
        let (
            Some(SequenceStatement::Bind {
                name: None,
                mark: None,
                constant: false,
                value,
                ..
            }),
            None,
        ) = (each.next(), each.next())
        else {
            return None;
        };
        let Form::Variable(index) = self.terms.form(result) else {
            return None;
        };
        match self.terms.inferable(value) {
            Ok(_) => None,
            Err(value) => (index == Index::INNERMOST).then_some(value),
        }
    }

    fn statement(&self, statement: SequenceStatement<'_>, then: &mut Vec<Work>) -> u32 {
        let names = |names: luminus_rules::terms::BranchNames<'_>| -> Vec<Option<String>> {
            (0..names.len())
                .map(|index| names.get(index).map(|name| self.text(name)))
                .collect()
        };
        let written = |names: &[Option<String>]| -> String {
            names
                .iter()
                .map(|name| name.clone().unwrap_or_else(|| "_".to_owned()))
                .collect::<Vec<_>>()
                .join(", ")
        };
        match statement {
            SequenceStatement::Bind {
                type_,
                name,
                mark,
                constant,
                value,
            } => {
                let name = name.map(|name| self.text(name));
                then.push(Work::Owned(format!(
                    "{}: {}{}",
                    name.clone().unwrap_or_else(|| "_".to_owned()),
                    class_word(mark),
                    if constant { "constant " } else { "" }
                )));
                then.push(Work::Term(type_, Around::Alone));
                then.push(Work::Text(" = "));
                then.push(Work::Term(value, Around::Given));
                then.push(Work::Text("; "));
                then.push(Work::BindTyped(name, type_));
                1
            }
            SequenceStatement::Open {
                value,
                names: bound,
            } => {
                let bound = names(bound);
                then.push(Work::Owned(format!("({}) = ", written(&bound))));
                then.push(Work::Term(value.term(), Around::Given));
                then.push(Work::Text("; "));
                let count = bound.len() as u32;
                then.extend(bound.into_iter().map(Work::Bind));
                count
            }
            SequenceStatement::Case(case) => self.case(case, then),
            SequenceStatement::Join {
                type_,
                name,
                value,
                ends,
            } => {
                let name = name.map(|name| self.text(name));
                let label = name.clone().unwrap_or_else(|| "_".to_owned());
                then.push(Work::Owned(format!("loop {label}: ")));
                then.push(Work::Term(type_, Around::Alone));
                if matches!(ends, Ends::Unbounded) {
                    then.push(Work::Text(" unbounded"));
                }
                then.push(Work::Text(" = "));
                then.push(Work::Bind(name.clone()));
                then.push(Work::Term(value, Around::Given));
                then.push(Work::Unbind(1));
                then.push(Work::Text("; "));
                then.push(Work::Bind(name));
                1
            }
        }
    }
}

impl<R: Read> Printer<'_, R> {
    /// The work that writes a case, and how many names it brings into
    /// scope for the statements after it: a `match`, or, where it has a
    /// rest, the binding by a pattern of the rest's constructor with the
    /// other branches after its `else`. A `match` writes a constructor by
    /// its name where the type of its scrutinee is at hand, and its
    /// default branch after `else`; a binding writes each by its number,
    /// which no way of writing the type of its value changes, and its
    /// default branch with no pattern.
    fn case(&self, case: Case<'_>, then: &mut Vec<Work>) -> u32 {
        let constructors = match case.rest {
            None => self.constructor_names(case.scrutinee.term()),
            Some(_) => Vec::new(),
        };
        let constructor = |number: ConstructorNumber| {
            number
                .item(&constructors)
                .cloned()
                .flatten()
                .unwrap_or_else(|| number.to_string())
        };
        let names = |names: luminus_rules::terms::BranchNames<'_>| -> Vec<Option<String>> {
            (0..names.len())
                .map(|index| names.get(index).map(|name| self.text(name)))
                .collect()
        };
        let written = |names: &[Option<String>]| -> String {
            names
                .iter()
                .map(|name| name.clone().unwrap_or_else(|| "_".to_owned()))
                .collect::<Vec<_>>()
                .join(", ")
        };
        let rest = case.rest.map(|rest| (rest.constructor, names(rest.names)));
        match &rest {
            None => {
                then.push(Work::Text("match "));
                then.push(Work::Term(case.scrutinee.term(), Around::Alone));
                then.push(Work::Text(" {"));
            }
            Some((number, bound)) => {
                then.push(Work::Owned(format!(
                    ".{}({}) = ",
                    constructor(*number),
                    written(bound)
                )));
                then.push(Work::Term(case.scrutinee.term(), Around::Given));
                then.push(Work::Text(" else {"));
            }
        }
        let branches = case
            .branches
            .iter()
            .map(|(number, branch)| (Some(number), branch))
            .chain(case.default.map(|branch| (None, branch)));
        for (number, branch) in branches {
            let form = self.terms.branch_form(branch);
            let branch_names = names(form.names);
            then.push(Work::Owned(match number {
                Some(number) => {
                    format!(" .{}({}) {{ ", constructor(number), written(&branch_names))
                }
                None if rest.is_none() => " else { ".to_owned(),
                None => format!(" {} {{ ", written(&branch_names)),
            }));
            let count = branch_names.len() as u32;
            then.extend(branch_names.into_iter().map(Work::Bind));
            then.push(Work::Term(form.body, Around::Alone));
            then.push(Work::Unbind(count));
            then.push(Work::Text(" }"));
        }
        let Some((_, bound)) = rest else {
            then.push(Work::Text(" }"));
            return 0;
        };
        then.push(Work::Text(" }; "));
        let count = bound.len() as u32;
        then.extend(bound.into_iter().map(Work::Bind));
        count
    }
}

/// How tightly an operator binds: `*` `/` `%`, then `+` `-`, then the
/// comparisons.
fn level_of(operator: &str) -> u8 {
    match operator {
        "*" | "/" | "%" => 2,
        "+" | "-" => 1,
        _ => 0,
    }
}

/// The word a mark writes before a type, with its space.
fn class_word(class: Option<Class>) -> &'static str {
    match class {
        None => "",
        Some(Class::Free) => "free ",
        Some(Class::Linear) => "linear ",
        Some(Class::Tracked) => "tracked ",
        Some(Class::Ghost) => "ghost ",
        Some(Class::Proposition) => "proposition ",
    }
}

/// The words a kind writes before `(`.
fn kind_word<U>(kind: Kinded<U>) -> &'static str {
    match kind {
        Kinded::Is(Kind::Erased) => "ghost function ",
        Kinded::Is(Kind::Tracked) => "tracked function ",
        Kinded::Is(Kind::Runs | Kind::Checked) | Kinded::Waits(_) => "function ",
    }
}

/// The names where the walk stands: the file's, the modules it reaches,
/// the members of the block in work and the binders open.
pub(crate) struct Spelling<'r, 's> {
    run: &'r luminus_checker_state::checker::CheckerState<'s>,
    writer: &'r luminus_rules::Writer<'s>,
    /// The name of each binder open, by its level.
    /// The name of each binder of the scope, the outermost first.
    levels: Vec<Option<String>>,
    /// The names of the fields and of the constructors of the types of
    /// the binders the term reads them of, by level (`local_names`).
    locals: Vec<(BinderLevel, LocalNames)>,
}

/// The names the type of a binder of the scope gives a term that reads a
/// field of it or takes it apart: none where it has no fields, or no
/// constructors.
#[derive(Clone, Default)]
pub struct LocalNames {
    fields: Option<Vec<Option<String>>>,
    constructors: Option<Vec<Option<String>>>,
    /// The fields of the record its `Pointer` points to.
    pointed: Option<Vec<Option<String>>>,
}

/// Where the terms of a member are read: the block in work or another.
#[derive(Clone, Copy)]
enum Reader<'a> {
    Work(&'a luminus_rules::Writer<'a>),
    Done(&'a Arc<Block>),
}

impl<'a> Reader<'a> {
    fn form(self, term: Term) -> Form<'a, ()> {
        match self {
            Self::Work(writer) => writer.form(term).with_unknown(|_| ()),
            Self::Done(block) => block.form(term).with_unknown(|never| match never {}),
        }
    }

    fn declaration(self, member: Member) -> Option<Declaration> {
        match self {
            Self::Work(writer) => writer.declaration(member),
            Self::Done(block) => block.declaration(member),
        }
    }

    fn constructors(self, former: Member) -> &'a [Member] {
        match self {
            Self::Work(writer) => writer.constructors(former),
            Self::Done(block) => block.constructors(former),
        }
    }

    /// The block read, none for the block in work.
    fn block(self) -> Option<&'a Arc<Block>> {
        match self {
            Self::Work(_) => None,
            Self::Done(block) => Some(block),
        }
    }

    /// The type a member gives: the result of the type it is declared
    /// with, where that is a function type, or the type itself.
    fn result_of(self, member: Member) -> Option<Term> {
        let type_ = self.declaration(member)?.type_();
        Some(match self.form(type_) {
            Form::FunctionType { result, .. } => result,
            Form::Variable(_)
            | Form::Mention(..)
            | Form::Sort(..)
            | Form::Function { .. }
            | Form::Application { .. }
            | Form::Sequence { .. }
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
            | Form::Unknown { .. } => type_,
        })
    }

    /// The former at the head of the type a member gives, where one is.
    fn former_of_result(self, member: Member) -> Option<(Self, Member)> {
        let result = self.result_of(member)?;
        let head = match self.form(result) {
            Form::Application { function, .. } => function.term(),
            Form::Variable(_)
            | Form::Mention(..)
            | Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::Function { .. }
            | Form::Sequence { .. }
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
            | Form::Unknown { .. } => result,
        };
        let Form::Mention(target, _) = self.form(head) else {
            return None;
        };
        Some(self.target(target))
    }

    fn text(self, name: luminus_rules::terms::Name) -> &'a str {
        match self {
            Self::Work(writer) => writer.text(name),
            Self::Done(block) => block.text(name),
        }
    }

    /// The block and the member a mention of these terms names.
    fn target(self, target: Target) -> (Self, Member) {
        match (self, target) {
            (_, Target::Own(member)) => (self, member),
            (Self::Work(writer), Target::Imported(import)) => {
                let (block, member) = writer.imported(import);
                (Self::Done(block), member)
            }
            (Self::Done(block), Target::Imported(import)) => {
                let (block, member) = block.imported(import);
                (Self::Done(block), member)
            }
        }
    }

    /// The names of the fields of a type these terms state: a tuple
    /// type's binders, or those of the one constructor of the `type` at
    /// its head past its parameters.
    fn fields_of_type(self, type_: Term) -> Option<Vec<Option<String>>> {
        let head = match self.form(type_) {
            Form::TupleType { binders } => {
                return Some(
                    (0..binders.len())
                        .map(|index| {
                            binders
                                .get(index)
                                .name
                                .map(|name| self.text(name).to_owned())
                        })
                        .collect(),
                );
            }
            Form::Application { function, .. } => function.term(),
            Form::Variable(_)
            | Form::Mention(..)
            | Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::Function { .. }
            | Form::Sequence { .. }
            | Form::Tuple { .. }
            | Form::Projection { .. }
            | Form::Primitive { .. }
            | Form::Cast { .. }
            | Form::Decided { .. }
            | Form::Ap { .. }
            | Form::Number { .. }
            | Form::Offset { .. }
            | Form::List { .. }
            | Form::Unknown { .. } => type_,
        };
        let Form::Mention(target, _) = self.form(head) else {
            return None;
        };
        let (reader, former) = self.target(target);
        reader.fields_of_former(former)
    }

    fn fields_of_former(self, former: Member) -> Option<Vec<Option<String>>> {
        let Some(Declaration::Former { parameters, .. }) = self.declaration(former) else {
            return None;
        };
        let [constructor] = self.constructors(former) else {
            return None;
        };
        let type_ = self.declaration(*constructor)?.type_();
        let Form::FunctionType { binders, .. } = self.form(type_) else {
            return Some(Vec::new());
        };
        Some(
            (parameters as usize..binders.len())
                .map(|index| {
                    binders
                        .get(index)
                        .name
                        .map(|name| self.text(name).to_owned())
                })
                .collect(),
        )
    }
}

impl<'r, 's> Spelling<'r, 's> {
    /// The names where the walk stands now. O(the scope).
    fn new<C: Reads<'s>>(check: &'r Checker<'s, C>) -> Self {
        let run = &check.state;
        let names = run.scope().iter().map(|entry| {
            let name = run.binders()[entry.binder as usize].name;
            name.map(str::to_owned)
        });
        Self::named(check, names.collect())
    }

    /// The names of the scope an unknown was made in, which may have
    /// closed since: of the binder of each local of its environment.
    /// O(the scope).
    fn of_unknown<C: Reads<'s>>(check: &'r Checker<'s, C>, unknown: Unknown) -> Self {
        let run = &check.state;
        let depth = check.scope_depth(unknown).unwrap_or(Depth::OUTERMOST);
        let names = depth.binders().map(|level| {
            let binder = *run.locals().get(&check.scope_local(unknown, level)?)?;
            run.binders()[binder as usize].name.map(str::to_owned)
        });
        Self::named(check, names.collect())
    }

    /// The names of a scope by level.
    fn named<C: Reads<'s>>(check: &'r Checker<'s, C>, mut levels: Vec<Option<String>>) -> Self {
        // A name an inner binder hides is written with `✝`, as Lean writes
        // one that cannot be reached: two binders of one name are told
        // apart, the innermost bare.
        let mut seen_names = Set::default();
        for name in levels.iter_mut().rev().flatten() {
            if !seen_names.insert(name.clone()) {
                name.push('✝');
            }
        }
        Self {
            run: &check.state,
            writer: check.writer(),
            levels,
            locals: Vec::new(),
        }
    }

    /// The operator a member stands for: the operation the field of an
    /// instance read in this run holds, or the role it plays
    /// (`printer.rs`, `operator_of_member`, `operator_of`).
    fn operator(&self, block: &Arc<Block>, member: Member) -> Option<&'static str> {
        if let Some(symbol) = crate::printer::operator_of_member(self.run, block, member) {
            return Some(symbol);
        }
        let module = self.run.home(Some(block))?;
        crate::printer::operator_of(module.names().role_of(block, member)?)
    }

    /// How a member that is no constructor is written where the walk
    /// stands: a name of the file or of a module it binds, or the name
    /// in its module behind the module's whole path.
    fn member(&self, block: Option<&Arc<Block>>, member: Member) -> String {
        let Some(block) = block else {
            return self
                .run
                .own()
                .iter()
                .filter(|(_, own)| own.member == Some(member))
                .map(|(name, _)| *name)
                .min_by_key(|name| (name.len(), *name))
                .unwrap_or("_")
                .to_owned();
        };
        if let Some((_, written)) = self.run.names().written(block, member) {
            return written.to_owned();
        }
        if let Some(module) = self.run.home(Some(block))
            && let Some((luminus_names::names::Reach::Own, name)) =
                module.names().written(block, member)
        {
            return format!("{}.{name}", module.name());
        }
        "_".to_owned()
    }
}

impl Naming for Spelling<'_, '_> {
    fn mention(&self, target: Target) -> Mentioned {
        let (block, member) = match target {
            Target::Own(member) => (None, member),
            Target::Imported(import) => {
                let (block, member) = self.writer.imported(import);
                (Some(block), member)
            }
        };
        let (declaration, binders) = match block {
            None => {
                let declaration = self.writer.declaration(member);
                (declaration, binders_of(self.writer, declaration))
            }
            Some(block) => {
                let declaration = block.declaration(member);
                (declaration, binders_of(&**block, declaration))
            }
        };
        let operator = block.and_then(|block| self.operator(block, member));
        if let Some(Declaration::Constructor { former, .. }) = declaration {
            let name = self
                .run
                .constructors(block, former)
                .and_then(|constructors| {
                    constructors
                        .iter()
                        .find(|constructor| constructor.member == member)
                })
                .and_then(|constructor| constructor.name.clone())
                .unwrap_or_default();
            let parameters = match block {
                None => self.writer.declaration(former),
                Some(block) => block.declaration(former),
            };
            let parameters = match parameters {
                Some(Declaration::Former { parameters, .. }) => parameters as usize,
                _ => 0,
            };
            return Mentioned {
                name,
                constructor_of: Some(self.member(block, former)),
                parameters,
                binders,
                operator,
            };
        }
        Mentioned {
            name: self.member(block, member),
            constructor_of: None,
            parameters: 0,
            binders,
            operator,
        }
    }

    fn local(&self, level: BinderLevel) -> Option<String> {
        let position = luminus_checker_state::checker::position_of(&self.levels, level)?;
        self.levels[position].clone()
    }

    fn fields(&self, of: FieldsOf) -> Option<Vec<Option<String>>> {
        let work = Reader::Work(self.writer);
        match of {
            FieldsOf::Local(level) => self
                .locals
                .iter()
                .find(|(at, _)| *at == level)
                .and_then(|(_, names)| names.fields.clone()),
            FieldsOf::Pointed(level) => self
                .locals
                .iter()
                .find(|(at, _)| *at == level)
                .and_then(|(_, names)| names.pointed.clone()),
            FieldsOf::Former(target) => {
                let (reader, former) = work.target(target);
                reader.fields_of_former(former)
            }
            FieldsOf::Result(target) => {
                let (reader, member) = work.target(target);
                reader.fields_of_type(reader.result_of(member)?)
            }
        }
    }

    fn constructors(&self, of: FieldsOf) -> Option<Vec<Option<String>>> {
        let work = Reader::Work(self.writer);
        let (reader, former) = match of {
            FieldsOf::Local(level) => {
                return self
                    .locals
                    .iter()
                    .find(|(at, _)| *at == level)
                    .and_then(|(_, names)| names.constructors.clone());
            }
            FieldsOf::Pointed(_) => return None,
            FieldsOf::Former(target) => work.target(target),
            FieldsOf::Result(target) => {
                let (reader, member) = work.target(target);
                reader.former_of_result(member)?
            }
        };
        let known = self.run.constructors(reader.block(), former)?;
        Some(named_by_number(reader.constructors(former), known))
    }
}

/// The name of each constructor of a former, by its number.
fn named_by_number(
    members: &[Member],
    known: &[luminus_names::names::Constructor],
) -> Vec<Option<String>> {
    members
        .iter()
        .map(|member| {
            known
                .iter()
                .find(|constructor| constructor.member == *member)
                .and_then(|constructor| constructor.name.clone())
        })
        .collect()
}

/// The names of the fields and of the constructors of the type of each
/// binder of the scope a term reads a field of or takes apart, by its
/// level, from the type of its local. O(the term as a tree, and the type
/// of each such binder).
fn local_names(check: &mut Checker<'_>, term: Term) -> Vec<(BinderLevel, LocalNames)> {
    let depth = check.writer().depth();
    let mut levels = Vec::new();
    let mut work = vec![(term, Inside::ROOT)];
    while let Some((term, around)) = work.pop() {
        let writer = &check.writer();
        let form = writer.form(term);
        let read: Vec<(Term, u32)> = match form {
            Form::Projection { value, .. } => vec![(value.term(), 0)],
            // The value each case takes apart, under the names before it.
            Form::Sequence { statements, .. } => {
                let mut before = 0;
                let mut read = Vec::new();
                for statement in statements.iter() {
                    if let SequenceStatement::Case(case) = statement {
                        read.push((case.scrutinee.term(), before));
                    }
                    before += statement.slots();
                }
                read
            }
            Form::Primitive {
                primitive: Primitive::FieldAddress { address, .. } | Primitive::View { address, .. },
                ..
            } => vec![(address.term(), 0)],
            Form::Variable(_)
            | Form::Mention(..)
            | Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::Function { .. }
            | Form::Application { .. }
            | Form::TupleType { .. }
            | Form::Tuple { .. }
            | Form::Primitive { .. }
            | Form::Cast { .. }
            | Form::Decided { .. }
            | Form::Ap { .. }
            | Form::Number { .. }
            | Form::Offset { .. }
            | Form::List { .. }
            | Form::Unknown { .. } => Vec::new(),
        };
        for (read, under) in read {
            if let Form::Variable(index) = writer.form(read)
                && let Some(outside) = around.under(under).outside(index)
                && let Some(level) = depth.binder_of(outside)
                && !levels.contains(&level)
            {
                levels.push(level);
            }
        }
        form.parts(|branch| writer.branch_form(branch), &mut |part, under| {
            work.push((part, around.under(under)));
        });
    }
    let mut found = Vec::new();
    for level in levels {
        let scope = &check.state.scope();
        let local =
            luminus_checker_state::checker::position_of(scope, level).map(|at| scope[at].local);
        let Some(local) = local.and_then(Value::local) else {
            continue;
        };
        let type_ = check.local_type(local);
        let fields = crate::printer::field_signs(check, type_)
            .worded()
            .flatten()
            .map(|(_, signs)| signs.into_iter().map(|sign| sign.name).collect());
        let constructors = match crate::printer::called_as_it_stands(check, type_)
            .worded()
            .flatten()
        {
            Some((mentioned, _)) => {
                let reader = match mentioned.block {
                    None => Reader::Work(check.writer()),
                    Some(block) => Reader::Done(block),
                };
                check
                    .state
                    .constructors(mentioned.block, mentioned.member)
                    .map(|known| named_by_number(reader.constructors(mentioned.member), known))
            }
            None => None,
        };
        let pointed = match check.pointed(type_).worded().flatten() {
            Some(of) => crate::printer::field_signs(check, of)
                .worded()
                .flatten()
                .map(|(_, signs)| signs.into_iter().map(|sign| sign.name).collect()),
            None => None,
        };
        found.push((
            level,
            LocalNames {
                fields,
                constructors,
                pointed,
            },
        ));
    }
    found
}

/// For each binder of the type a member is declared with, whether a call
/// leaves it out, and its name.
fn binders_of<R: Read>(terms: &R, declaration: Option<Declaration>) -> Vec<(bool, Option<String>)> {
    let Some(declaration) = declaration else {
        return Vec::new();
    };
    match terms.form(declaration.type_()) {
        Form::FunctionType { binders, .. } => (0..binders.len())
            .map(|index| {
                let binder = binders.get(index);
                (
                    !matches!(binder.default, Default::Written),
                    binder.name.map(|name| terms.text(name).to_owned()),
                )
            })
            .collect(),
        Form::Variable(_)
        | Form::Mention(..)
        | Form::Sort(..)
        | Form::Function { .. }
        | Form::Application { .. }
        | Form::Sequence { .. }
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
        | Form::Unknown { .. } => Vec::new(),
    }
}

/// A value written as a term where the walk stands, to name it in a
/// message: `_` where it does not write back in the scope.
pub fn printed<'s, C: Says<'s>>(check: &mut Checker<'s, C>, value: Value) -> String {
    let Some(term) = check
        .rules
        .quote_settled(value, luminus_rules::QuoteTarget::Here)
        .worded()
    else {
        return "_".to_owned();
    };
    let locals = C::local_names(check, term);
    let writer = check.writer();
    let mut spelling = Spelling::new(check);
    spelling.locals = locals;
    print(
        writer,
        &spelling,
        writer.depth(),
        &|unknown| writer.solution(unknown),
        term,
        Mode::Message,
    )
}

/// A value written as a term of the scope an unknown was made in, which
/// may have closed since: `_` where it does not write back there.
pub fn printed_in<'s, C: Says<'s>>(
    check: &mut Checker<'s, C>,
    value: Value,
    unknown: Unknown,
) -> String {
    let target = luminus_rules::QuoteTarget::ScopeOf(unknown);
    let Some(term) = check.rules.quote_settled(value, target).worded() else {
        return "_".to_owned();
    };
    let spelling = Spelling::of_unknown(check, unknown);
    let writer = &check.writer();
    print(
        writer,
        &spelling,
        writer.unknown_depth(unknown),
        &|unknown| writer.solution(unknown),
        term,
        Mode::Message,
    )
}

/// The solution of an unknown written where the walk stands, where it
/// has one. O(the solution as a term).
pub fn printed_solution<'s, C: Says<'s>>(
    check: &mut Checker<'s, C>,
    unknown: Unknown,
) -> Option<String> {
    let term = check.writer().solution(unknown)?;
    let spelling = Spelling::of_unknown(check, unknown);
    let writer = &check.writer();
    Some(print(
        writer,
        &spelling,
        writer.unknown_depth(unknown),
        &|unknown| writer.solution(unknown),
        term,
        Mode::Message,
    ))
}

/// LUS2001 where a part of the type `found` stands where `expected` is
/// asked: the two types as written, and where they print the same, the
/// first argument that differs, by name, on both sides (`language/
/// syntax.md`, Messages), found by the rule of `section`. O(the two
/// types as terms).
pub fn mismatch<'s, C: Says<'s>>(
    check: &mut Checker<'s, C>,
    found: Value,
    expected: Value,
    section: &str,
    at: impl luminus_checker_state::checker::Where,
) -> luminus_checker_state::checker::Stop {
    let quoted = |check: &mut Checker<'s, C>, value| {
        check
            .rules
            .quote_settled(value, luminus_rules::QuoteTarget::Here)
            .worded()
    };
    let (found_term, expected_term) = (quoted(check, found), quoted(check, expected));
    let mut locals = Vec::new();
    for term in [found_term, expected_term].into_iter().flatten() {
        locals.extend(C::local_names(check, term));
    }
    let writer = check.writer();
    let mut spelling = Spelling::new(check);
    spelling.locals = locals;
    let written = |term: Option<Term>, mode| {
        term.map_or_else(
            || "_".to_owned(),
            |term| {
                print(
                    writer,
                    &spelling,
                    writer.depth(),
                    &|unknown| writer.solution(unknown),
                    term,
                    mode,
                )
            },
        )
    };
    let (found_text, expected_text) = (
        written(found_term, Mode::Message),
        written(expected_term, Mode::Message),
    );
    let mut message = Message::new("expected `{expected}`, found `{found}`")
        .with("expected", DataValue::Text(expected_text.clone()))
        .with("found", DataValue::Text(found_text.clone()));
    if found_text == expected_text
        && let (Some(mut left), Some(mut right)) = (found_term, expected_term)
    {
        // Down the arguments that differ to the first one with a name.
        let core = |term| written(Some(term), Mode::Core);
        while let (
            Form::Application {
                function: left_function,
                arguments: left_arguments,
            },
            Form::Application {
                function: right_function,
                arguments: right_arguments,
            },
        ) = (writer.form(left), writer.form(right))
        {
            if core(left_function.term()) != core(right_function.term())
                || left_arguments.len() != right_arguments.len()
            {
                break;
            }
            let Some(index) = (0..left_arguments.len())
                .find(|&index| core(left_arguments.get(index)) != core(right_arguments.get(index)))
            else {
                break;
            };
            let (left_argument, right_argument) =
                (left_arguments.get(index), right_arguments.get(index));
            let name = match writer.form(left_function.term()) {
                Form::Mention(target, _) => spelling
                    .mention(target)
                    .binders
                    .get(index)
                    .and_then(|(_, name)| name.clone()),
                Form::Variable(_)
                | Form::Sort(..)
                | Form::FunctionType { .. }
                | Form::Function { .. }
                | Form::Application { .. }
                | Form::Sequence { .. }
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
            if let Some(name) = name {
                message = Message::new(
                    "expected `{expected}`, found `{found}`, which differ at `{argument}`: \
                     `{argument} = {expected_argument}` is expected, and \
                     `{argument} = {found_argument}` found",
                )
                .with("expected", DataValue::Text(expected_text.clone()))
                .with("found", DataValue::Text(found_text.clone()))
                .with("argument", DataValue::Text(name))
                .with(
                    "expected_argument",
                    DataValue::Text(written(Some(right_argument), Mode::Message)),
                )
                .with(
                    "found_argument",
                    DataValue::Text(written(Some(left_argument), Mode::Message)),
                );
                break;
            }
            (left, right) = (left_argument, right_argument);
        }
    }
    check.state.error_found_by(
        luminus_diagnostics::Code::TypeMismatch,
        section,
        at,
        message,
    )
}

/// `luminus dump core`: each member of each block of a module, in the
/// order of its blocks, as the core holds it (`language/errors.md`,
/// Terms): every call by its name and every constructor with its type
/// before the dot, a name resolved as the module's file writes it. O(the
/// terms of the module).
#[must_use]
pub fn dump_core(
    module: &luminus_names::names::Module,
    program: &luminus_names::names::Program,
) -> String {
    let mut out = String::new();
    for block in module.names().blocks() {
        let naming = Dumped {
            block,
            names: module.names(),
            program,
        };
        for member in block.members() {
            let Some(declaration) = block.declaration(member) else {
                continue;
            };
            let written = |term| {
                print(
                    &**block,
                    &naming,
                    Depth::OUTERMOST,
                    &|never| match never {},
                    term,
                    Mode::Core,
                )
            };
            let name = naming.member(Some(block), member);
            match declaration {
                Declaration::Constructor { .. } => continue,
                Declaration::Declared { type_ } => {
                    out.push_str(&format!("{name}: {};\n", written(type_)));
                }
                Declaration::Definition { type_, body } => {
                    out.push_str(&format!(
                        "{name}: {} = {};\n",
                        written(type_),
                        written(body)
                    ));
                }
                Declaration::External { type_, .. } => {
                    out.push_str(&format!("external {name}: {};\n", written(type_)));
                }
                Declaration::StaticCell { type_, call } => {
                    out.push_str(&format!(
                        "{name}: {} = {};\n",
                        written(type_),
                        written(call)
                    ));
                }
                Declaration::Former { type_, .. } => {
                    let constructors: Vec<String> = block
                        .constructors(member)
                        .iter()
                        .map(|constructor| {
                            let type_ = block
                                .declaration(*constructor)
                                .map_or_else(|| "_".to_owned(), |it| written(it.type_()));
                            let name = naming
                                .constructor_name(Some(block), member, *constructor)
                                .unwrap_or_default();
                            format!("{name}: {type_}")
                        })
                        .collect();
                    out.push_str(&format!(
                        "{name}: {} = type {{ {} }};\n",
                        written(type_),
                        constructors.join(", ")
                    ));
                }
            }
        }
    }
    out
}

/// The names a frozen block of a module is written with.
struct Dumped<'a> {
    block: &'a Arc<Block>,
    names: &'a luminus_names::names::Names,
    program: &'a luminus_names::names::Program,
}

impl Dumped<'_> {
    fn resolve(&self, target: Target) -> (&Arc<Block>, Member) {
        match target {
            Target::Own(member) => (self.block, member),
            Target::Imported(import) => self.block.imported(import),
        }
    }

    /// A member as the module's file writes it, or behind its module's
    /// path.
    fn member(&self, block: Option<&Arc<Block>>, member: Member) -> String {
        let block = block.unwrap_or(self.block);
        if let Some((_, written)) = self.names.written(block, member) {
            return written.to_owned();
        }
        if let Some(module) = self.program.home(Arc::as_ptr(block) as usize)
            && let Some((luminus_names::names::Reach::Own, name)) =
                module.names().written(block, member)
        {
            return format!("{}.{name}", module.name());
        }
        "_".to_owned()
    }

    fn constructor_name(
        &self,
        block: Option<&Arc<Block>>,
        former: Member,
        constructor: Member,
    ) -> Option<String> {
        let block = block.unwrap_or(self.block);
        let address = Arc::as_ptr(block) as usize;
        let names = self
            .program
            .home(address)
            .map_or(self.names, |module| module.names());
        names
            .types()
            .get(&(address, former))?
            .iter()
            .find(|known| known.member == constructor)?
            .name
            .clone()
    }
}

impl Naming for Dumped<'_> {
    fn mention(&self, target: Target) -> Mentioned {
        let (block, member) = self.resolve(target);
        let declaration = block.declaration(member);
        let binders = binders_of(&**block, declaration);
        if let Some(Declaration::Constructor { former, .. }) = declaration {
            let parameters = match block.declaration(former) {
                Some(Declaration::Former { parameters, .. }) => parameters as usize,
                _ => 0,
            };
            return Mentioned {
                name: self
                    .constructor_name(Some(block), former, member)
                    .unwrap_or_default(),
                constructor_of: Some(self.member(Some(block), former)),
                parameters,
                binders,
                operator: None,
            };
        }
        Mentioned {
            name: self.member(Some(block), member),
            constructor_of: None,
            parameters: 0,
            binders,
            operator: None,
        }
    }

    fn local(&self, _level: BinderLevel) -> Option<String> {
        None
    }

    fn fields(&self, of: FieldsOf) -> Option<Vec<Option<String>>> {
        let (target, result) = match of {
            FieldsOf::Local(_) | FieldsOf::Pointed(_) => return None,
            FieldsOf::Former(target) => (target, false),
            FieldsOf::Result(target) => (target, true),
        };
        let (block, member) = self.resolve(target);
        let reader = Reader::Done(block);
        if !result {
            return reader.fields_of_former(member);
        }
        reader.fields_of_type(reader.result_of(member)?)
    }

    fn constructors(&self, of: FieldsOf) -> Option<Vec<Option<String>>> {
        let (block, former) = match of {
            FieldsOf::Local(_) | FieldsOf::Pointed(_) => return None,
            FieldsOf::Former(target) => self.resolve(target),
            FieldsOf::Result(target) => {
                let (block, member) = self.resolve(target);
                let (reader, former) = Reader::Done(block).former_of_result(member)?;
                (reader.block()?, former)
            }
        };
        let address = Arc::as_ptr(block) as usize;
        let names = self
            .program
            .home(address)
            .map_or(self.names, |module| module.names());
        let known = names.types().get(&(address, former))?;
        Some(named_by_number(block.constructors(former), known))
    }
}

/// The operator a role is written as, where a call of it is one
/// (`printer.rs`): the function of each operation over any instance of
/// its trait, the orders of two floats, which no instance says, and the
/// fractions that write a part and a rational. O(the rows).
pub(crate) fn operator_of(name: Role) -> Option<&'static str> {
    match name {
        Role::PartFraction | Role::RationalFraction => return Some("/"),
        Role::Before => return Some("<"),
        Role::BeforeOrSame => return Some("<="),
        Role::Unit
        | Role::Empty
        | Role::Equal
        | Role::Equivalent
        | Role::Quotient
        | Role::Objective
        | Role::Splits
        | Role::Capturable
        | Role::NoSize
        | Role::Plain
        | Role::NoMask
        | Role::OneValue
        | Role::Depth
        | Role::Nodes
        | Role::Computes
        | Role::Gives
        | Role::Natural
        | Role::Integer
        | Role::Bool
        | Role::List
        | Role::StaticCell
        | Role::Obligations
        | Role::ThreadId
        | Role::FirstThread
        | Role::Bound
        | Role::InvariantKind
        | Role::Mask
        | Role::Signal
        | Role::Device
        | Role::Sign
        | Role::Width
        | Role::FixedInteger
        | Role::Part
        | Role::Rational
        | Role::NaturalSum
        | Role::TruncatedDifference
        | Role::Half
        | Role::QuotientCount
        | Role::RemainderCount
        | Role::NaturalProduct
        | Role::PowerOfTwo
        | Role::NaturalLessOrEqual
        | Role::SignedDifference
        | Role::NaturalOf
        | Role::IntegerOf
        | Role::NaturalTotalQuotient
        | Role::NaturalTotalRemainder
        | Role::IntegerTotalQuotient
        | Role::IntegerTotalRemainder
        | Role::FlooredQuotient
        | Role::Modulo
        | Role::IntegerMinimum
        | Role::IntegerMaximum
        | Role::Frozen
        | Role::Thread
        | Role::Array
        | Role::Shell
        | Role::NamedPiece
        | Role::Option
        | Role::Effects
        | Role::Event
        | Role::Exited
        | Role::Result
        | Role::Access
        | Role::Fractional
        | Role::Freezable
        | Role::Divisible
        | Role::Shelled
        | Role::Forgettable
        | Role::Sliceable
        | Role::Reinterpretable
        | Role::EqualContentsGiveEqualArrays
        | Role::Opened
        | Role::Fence
        | Role::Load
        | Role::Store
        | Role::CompareExchange
        | Role::ReadModifyWrite
        | Role::RiseLoad
        | Role::RiseStore
        | Role::SequentialLoad
        | Role::SequentialStore
        | Role::SequentialCompareExchange
        | Role::SequentialReadModifyWrite
        | Role::Resolve
        | Role::WaitsOn
        | Role::Observe
        | Role::Observed
        | Role::Waited
        | Role::Observable
        | Role::Progress
        | Role::Progressed
        | Role::Pointer
        | Role::Byte
        | Role::Unaligned
        | Role::Pack
        | Role::Unpack
        | Role::Float
        | Role::Precision
        | Role::LayoutOf
        | Role::Layout
        | Role::Scalar
        | Role::Allocate
        | Role::Read
        | Role::MoveOut
        | Role::Write
        | Role::AddressOf
        | Role::DecideAddressEqual
        | Role::DecideAddressNotEqual
        | Role::TokenBounded
        | Role::TokensApart
        | Role::TokensAgree
        | Role::BelowFrozen
        | Role::Placed
        | Role::View
        | Role::ViewEqual
        | Role::ViewDiffer
        | Role::ViewNotDiffer
        | Role::ViewInRange
        | Role::ViewInjective
        | Role::Symmetry
        | Role::Transitivity
        | Role::Congruence
        | Role::Not
        | Role::Decision
        | Role::Content
        | Role::ArrayLength
        | Role::Frame
        | Role::FrameCell
        | Role::Alloca
        | Role::Held
        | Role::EndCell
        | Role::Text
        | Role::TextOf
        | Role::TextAddress
        | Role::TextFrozen
        | Role::ConstantAddress
        | Role::ConstantFrozen
        | Role::ReadAt
        | Role::MoveOutAt
        | Role::WriteAt
        | Role::IndexOf
        | Role::AtCell
        | Role::AtOffset
        | Role::Outer
        | Role::Retype
        | Role::Full
        | Role::Filled
        | Role::DecideNot
        | Role::Accessible
        | Role::EveryNaturalIsAccessible
        | Role::NaturalFirstPairsAreAccessible
        | Role::Length
        | Role::Append
        | Role::Take
        | Role::Drop
        | Role::Update
        | Role::Contents
        | Role::ContentAt
        | Role::FilledCells
        | Role::Solid
        | Role::ValueWithoutArrayIsFilled
        | Role::PrependKeepsCellsFilled
        | Role::Lexicographic
        | Role::Replicate
        | Role::NaturalDifference
        | Role::NaturalQuotient
        | Role::NaturalRemainder
        | Role::NaturalLess
        | Role::IntegerSum
        | Role::IntegerNegation
        | Role::IntegerDifference
        | Role::IntegerProduct
        | Role::IntegerQuotient
        | Role::IntegerRemainder
        | Role::IntegerLess
        | Role::IntegerLessOrEqual
        | Role::Absurd
        | Role::Convert
        | Role::FixedIntegerSum
        | Role::FixedIntegerDifference
        | Role::FixedIntegerProduct
        | Role::FixedIntegerQuotient
        | Role::FixedIntegerRemainder
        | Role::FixedIntegerMinimum
        | Role::FixedIntegerMaximum
        | Role::FixedIntegerLess
        | Role::FixedIntegerLessOrEqual
        | Role::PartQuotient
        | Role::PartInverse
        | Role::PartSum
        | Role::PartProduct
        | Role::PartLess
        | Role::PartLessOrEqual
        | Role::PartTop
        | Role::PartBottom
        | Role::PartHalf
        | Role::PartRest
        | Role::PartTopIsPositive
        | Role::PartBottomIsPositive
        | Role::PartFractionKeepsRatio
        | Role::PartsOfEqualCrossProductsAreEqual
        | Role::RationalTop
        | Role::RationalBottom
        | Role::RationalSum
        | Role::RationalProduct
        | Role::RationalNegation
        | Role::RationalDivided
        | Role::RationalInverse
        | Role::RationalDifference
        | Role::RationalLess
        | Role::RationalLessOrEqual
        | Role::RationalBottomIsPositive
        | Role::RationalFractionKeepsRatio
        | Role::RationalsOfEqualCrossProductsAreEqual
        | Role::DecideNaturalLess
        | Role::DecideNaturalLessOrEqual
        | Role::DecideNaturalEqual
        | Role::DecideIntegerLess
        | Role::DecideIntegerLessOrEqual
        | Role::DecideIntegerEqual
        | Role::DecideFixedIntegerLess
        | Role::DecideFixedIntegerLessOrEqual
        | Role::DecideFixedIntegerEqual
        | Role::DecideFixedIntegerNotEqual
        | Role::DecidePartLess
        | Role::DecidePartLessOrEqual
        | Role::DecidePartEqual
        | Role::FromBits
        | Role::FloatLiteral
        | Role::Vector
        | Role::LaneCount
        | Role::Lane
        | Role::Splat
        | Role::Insert
        | Role::Rep
        | Role::RepCells
        | Role::FixedIntegerBytes
        | Role::AddressRep
        | Role::Valid
        | Role::Kept
        | Role::ToBytes
        | Role::CellsAsArray
        | Role::Bounded
        | Role::HeldBounded
        | Role::BytesOf
        | Role::Number
        | Role::Piece
        | Role::AddressAs
        | Role::FromNumbers
        | Role::Numbers
        | Role::NumbersAtReadAsInteger
        | Role::NumberAt
        | Role::NumberAtReadsAsByte
        | Role::Whole
        | Role::SizeOf
        | Role::BitsOf
        | Role::FloatSum
        | Role::FloatDifference
        | Role::FloatProduct
        | Role::FloatQuotient
        | Role::Same
        | Role::DecideBefore
        | Role::DecideBeforeOrSame
        | Role::DecideSame
        | Role::DecideNotSame
        | Role::Order
        | Role::DecidableOrder
        | Role::DecidableEquality
        | Role::Addition
        | Role::Monoid
        | Role::Subtraction
        | Role::Multiplication
        | Role::Division
        | Role::Remainder
        | Role::Less
        | Role::LessOrEqual
        | Role::Minimum
        | Role::Maximum
        | Role::SumOf
        | Role::DifferenceOf
        | Role::ProductOf
        | Role::QuotientOf
        | Role::RemainderOf => {}
    }
    FUNCTIONS
        .into_iter()
        .find_map(|(operation, function)| (name == function).then(|| operation.symbol())?)
}

/// The operator a member is written as, where a call of it is one
/// (`printer.rs`): the operation of numbers the run holds it as
/// (`CheckerState::operation_of`). O(1) expected.
pub(crate) fn operator_of_member(
    run: &luminus_checker_state::checker::CheckerState<'_>,
    block: &std::sync::Arc<luminus_rules::terms::Block>,
    member: luminus_rules::terms::Member,
) -> Option<&'static str> {
    run.operation_of(block, member)?.symbol()
}

/// The fields of a record type, and what each writes beside its type;
/// none where the type is no record.
pub fn field_signs(
    check: &mut Checker<'_>,
    type_: Value,
) -> Stopping<Option<(luminus_rules::Fields, Vec<Sign>)>> {
    let fields = check.fields(type_)?;
    signs_of(check, type_, fields)
}

/// The fields of a value of a type with their names, read off its
/// constructor (`Check::fields_by_constructor`): those of a record, of
/// the constructor a branch knows the value is, or of the one the
/// indices of its type leave. With no value, the type alone tells.
pub fn constructor_field_signs(
    check: &mut Checker<'_>,
    type_: Value,
    value: Option<Value>,
) -> Stopping<Option<(luminus_rules::Fields, Vec<Sign>)>> {
    let fields = check.fields_by_constructor(type_, value)?;
    signs_of(check, type_, fields)
}

/// The fields of the constructor of that number of a type, with the
/// signs of their binders; none where it has no such constructor.
pub fn constructor_field_signs_at(
    check: &mut Checker<'_>,
    type_: Value,
    constructor: luminus_rules::terms::ConstructorNumber,
) -> Stopping<Option<(luminus_rules::Fields, Vec<Sign>)>> {
    let fields = check.fields_at_constructor(type_, constructor)?;
    signs_of(check, type_, fields)
}

pub(crate) fn signs_of(
    check: &mut Checker<'_>,
    type_: Value,
    fields: Option<luminus_rules::Fields>,
) -> Stopping<Option<(luminus_rules::Fields, Vec<Sign>)>> {
    let Some(fields) = fields else {
        let weak = check.weak_head(type_)?;
        if let (Shape::Unknown { unknown, .. }, _) = check.shape(weak)? {
            return Err(luminus_checker_state::checker::waits(unknown));
        }
        return Ok(None);
    };
    let signs = match &fields.telescope {
        Some(telescope) => {
            let all = check.signature(telescope)?;
            all[telescope.given() as usize..].to_vec()
        }
        None => Vec::new(),
    };
    Ok(Some((fields, signs)))
}

/// `called`, as the value stands, for a rule's reading that answers a
/// refusal of the rules'.
pub fn called_as_it_stands<'s>(
    check: &mut Check<'s>,
    value: Value,
) -> Result<Option<(luminus_rules::Mentioned<'s>, Option<Arguments>)>, Wrong> {
    let weak = check.weak_head(value)?;
    Ok(match check.shape(weak)?.0 {
        Shape::Rigid(mentioned, arguments) => Some((mentioned, arguments)),
        Shape::Sort(..)
        | Shape::FunctionType
        | Shape::Function
        | Shape::TupleType
        | Shape::Tuple(_)
        | Shape::Local(_)
        | Shape::Unknown { .. }
        | Shape::Neutral(_)
        | Shape::Literal(_) => None,
    })
}

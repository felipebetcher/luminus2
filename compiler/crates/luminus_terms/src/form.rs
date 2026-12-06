//! The forms of a core term, as a reader sees them: a term one level
//! deep (`Form`), a branch, and the lists of terms a form holds.
//!
//! tidy(costless): types: the forms of a term as a reader sees them, each read states its cost

use crate::declaration::{Class, Default, Kinded};
use crate::handles::{Branch, Offsets, Site, Target, Term};
use crate::inferable::Inferable;
use crate::known::Primitive;
use crate::statements::{Binders, BranchNames, Case, CaseAt, SequenceStatement, Statements};

/// A term, one level deep. `U` is what an unknown is to the reader.
#[derive(Clone, Copy, Debug)]
// tidy(asked_whole): a question of `Form`
pub enum Form<'t, U> {
    /// A variable: the binder it names (`Index`, `scope.rs`).
    Variable(crate::Index),
    Mention(Target, Option<Site>),
    /// A sort of a class, at the level its site names; with none, at the
    /// lowest level, below every level (`lowest`).
    Sort(Option<Class>, Option<Site>),
    FunctionType {
        kind: Kinded<U>,
        binders: Binders<'t>,
        /// Under every binder.
        result: Term,
    },
    Function {
        kind: Kinded<U>,
        binders: Binders<'t>,
        /// Under every binder.
        body: Term,
    },
    /// A call that gives every argument.
    Application {
        function: Inferable,
        arguments: Terms<'t>,
    },
    /// Statements that each bind names for those after them, then a
    /// result under all of them. A case among the statements has a rest
    /// (`SequenceStatement::Case`).
    Sequence {
        statements: Statements<'t>,
        result: Term,
    },
    /// A case with no rest, whose value is the case's: a `match`. It
    /// binds no name.
    Match(Case<'t>),
    /// A tuple type: its binders are its fields.
    TupleType {
        binders: Binders<'t>,
    },
    /// A value of a tuple type, one term for each field.
    Tuple {
        fields: Terms<'t>,
    },
    /// The field `field`, counted from zero among the fields, of a value
    /// of a tuple type or of a `type` of one constructor.
    Projection {
        value: Inferable,
        field: u32,
    },
    /// An operation only the checker writes, with the type it states and
    /// its parts by name (`Primitive`). Its rule derives the type and
    /// compares it with the one stated.
    Primitive {
        type_: Term,
        primitive: Primitive<Inferables<'t>, Terms<'t>>,
    },
    /// A value of the type `from` seen at the type `to`, along a proof
    /// that the two types are equal (`language/theory.md`, Cast). Only
    /// the checker writes one.
    Cast {
        from: Term,
        to: Term,
        proof: Inferable,
        value: Term,
    },
    /// A hole the checker decided (`language/proofs.md`, Proofs), by the
    /// certificate (`arithmetic.rs`, in words). Only the checker writes
    /// one. It is closed: `goal` is a function type that reads nothing of
    /// the scope, whose first `locals` binders are the locals the proof
    /// reads and whose other binders are its hypotheses, each at the type
    /// the reading read it at; its result is what is proved. So a term
    /// that substitutes into the scope never reaches what the certificate
    /// was made for: the proof is applied to the values of the locals and
    /// the hypotheses at its site.
    Decided {
        goal: Term,
        locals: u32,
        certificate: &'t [u32],
    },
    /// The proof that `family` gives equal types at two equal values:
    /// `proof` is of the equality of `left` and `right`
    /// (`language/theory.md`, Ap). Only the checker writes one.
    Ap {
        family: Inferable,
        left: Term,
        right: Term,
        proof: Inferable,
    },
    /// A number, in binary: a `Natural`, or an integer of a fixed sign
    /// and width, as its type says (`language/values.md`, Literals).
    /// The magnitude is words of 32 bits, the lowest first, with no
    /// zero word at its high end (`luminus_structures::natural`).
    Number {
        type_: Term,
        negative: bool,
        magnitude: &'t [u32],
    },
    /// A closed number, above zero, more than a value of the `Natural`
    /// the term states: `.Successor` that many times over it, in one
    /// node.
    Offset {
        type_: Term,
        by: &'t [u32],
        rest: Term,
    },
    /// The values of a list, in order, at the type the term states.
    List {
        type_: Term,
        items: Terms<'t>,
    },
    /// An unknown, read in the scope it was made in: `under` binders were
    /// opened since, and stand between that scope and this mention.
    Unknown {
        unknown: U,
        under: u32,
    },
}

impl<'t, U> Form<'t, U> {
    /// The variable a term is, by its index. O(1).
    #[must_use]
    pub fn variable(self) -> Option<crate::Index> {
        match self {
            Self::Variable(index) => Some(index),
            Self::Mention(..)
            | Self::Sort(..)
            | Self::FunctionType { .. }
            | Self::Function { .. }
            | Self::Application { .. }
            | Self::Sequence { .. }
            | Self::Match(..)
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::Projection { .. }
            | Self::Primitive { .. }
            | Self::Cast { .. }
            | Self::Decided { .. }
            | Self::Ap { .. }
            | Self::Number { .. }
            | Self::Offset { .. }
            | Self::List { .. }
            | Self::Unknown { .. } => None,
        }
    }

    /// The member a term mentions, and the site it is read at. O(1).
    #[must_use]
    pub fn mention(self) -> Option<(Target, Option<Site>)> {
        match self {
            Self::Mention(target, site) => Some((target, site)),
            Self::Variable(..)
            | Self::Sort(..)
            | Self::FunctionType { .. }
            | Self::Function { .. }
            | Self::Application { .. }
            | Self::Sequence { .. }
            | Self::Match(..)
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::Projection { .. }
            | Self::Primitive { .. }
            | Self::Cast { .. }
            | Self::Decided { .. }
            | Self::Ap { .. }
            | Self::Number { .. }
            | Self::Offset { .. }
            | Self::List { .. }
            | Self::Unknown { .. } => None,
        }
    }

    /// The kind, the binders and the result of a function type. O(1).
    #[must_use]
    pub fn function_type(self) -> Option<(Kinded<U>, Binders<'t>, Term)> {
        match self {
            Self::FunctionType {
                kind,
                binders,
                result,
            } => Some((kind, binders, result)),
            Self::Variable(..)
            | Self::Mention(..)
            | Self::Sort(..)
            | Self::Function { .. }
            | Self::Application { .. }
            | Self::Sequence { .. }
            | Self::Match(..)
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::Projection { .. }
            | Self::Primitive { .. }
            | Self::Cast { .. }
            | Self::Decided { .. }
            | Self::Ap { .. }
            | Self::Number { .. }
            | Self::Offset { .. }
            | Self::List { .. }
            | Self::Unknown { .. } => None,
        }
    }

    /// The kind, the binders and the body of a function. O(1).
    #[must_use]
    pub fn function(self) -> Option<(Kinded<U>, Binders<'t>, Term)> {
        match self {
            Self::Function {
                kind,
                binders,
                body,
            } => Some((kind, binders, body)),
            Self::Variable(..)
            | Self::Mention(..)
            | Self::Sort(..)
            | Self::FunctionType { .. }
            | Self::Application { .. }
            | Self::Sequence { .. }
            | Self::Match(..)
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::Projection { .. }
            | Self::Primitive { .. }
            | Self::Cast { .. }
            | Self::Decided { .. }
            | Self::Ap { .. }
            | Self::Number { .. }
            | Self::Offset { .. }
            | Self::List { .. }
            | Self::Unknown { .. } => None,
        }
    }

    /// The function and the arguments of an application. O(1).
    #[must_use]
    pub fn application(self) -> Option<(Inferable, Terms<'t>)> {
        match self {
            Self::Application {
                function,
                arguments,
            } => Some((function, arguments)),
            Self::Variable(..)
            | Self::Mention(..)
            | Self::Sort(..)
            | Self::FunctionType { .. }
            | Self::Function { .. }
            | Self::Sequence { .. }
            | Self::Match(..)
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::Projection { .. }
            | Self::Primitive { .. }
            | Self::Cast { .. }
            | Self::Decided { .. }
            | Self::Ap { .. }
            | Self::Number { .. }
            | Self::Offset { .. }
            | Self::List { .. }
            | Self::Unknown { .. } => None,
        }
    }

    /// The case at a cursor, as `StatementCursor::word` gives it: the
    /// statement of a sequence there, with its rest, or a `match`, which
    /// stands at the cursor of zero. None where no case stands there.
    /// O(1).
    #[must_use]
    pub fn case_at(self, cursor: u32) -> Option<CaseAt<'t>> {
        match self {
            Self::Sequence { statements, .. } => match statements.read(statements.at(cursor))? {
                (SequenceStatement::Case(take), _) => Some(CaseAt::Statement(take)),
                (
                    SequenceStatement::Bind { .. }
                    | SequenceStatement::Open { .. }
                    | SequenceStatement::Join { .. },
                    _,
                ) => None,
            },
            Self::Match(case) => (cursor == 0).then_some(CaseAt::Match(case)),
            Self::Variable(..)
            | Self::Mention(..)
            | Self::Sort(..)
            | Self::FunctionType { .. }
            | Self::Function { .. }
            | Self::Application { .. }
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::Projection { .. }
            | Self::Primitive { .. }
            | Self::Cast { .. }
            | Self::Decided { .. }
            | Self::Ap { .. }
            | Self::Number { .. }
            | Self::Offset { .. }
            | Self::List { .. }
            | Self::Unknown { .. } => None,
        }
    }

    /// The case of a `match`. O(1).
    #[must_use]
    pub fn case(self) -> Option<Case<'t>> {
        match self {
            Self::Match(case) => Some(case),
            Self::Variable(..)
            | Self::Mention(..)
            | Self::Sort(..)
            | Self::FunctionType { .. }
            | Self::Function { .. }
            | Self::Application { .. }
            | Self::Sequence { .. }
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::Projection { .. }
            | Self::Primitive { .. }
            | Self::Cast { .. }
            | Self::Decided { .. }
            | Self::Ap { .. }
            | Self::Number { .. }
            | Self::Offset { .. }
            | Self::List { .. }
            | Self::Unknown { .. } => None,
        }
    }

    /// The statements and the result of a sequence. O(1).
    #[must_use]
    pub fn sequence(self) -> Option<(Statements<'t>, Term)> {
        match self {
            Self::Sequence { statements, result } => Some((statements, result)),
            Self::Match(..)
            | Self::Variable(..)
            | Self::Mention(..)
            | Self::Sort(..)
            | Self::FunctionType { .. }
            | Self::Function { .. }
            | Self::Application { .. }
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::Projection { .. }
            | Self::Primitive { .. }
            | Self::Cast { .. }
            | Self::Decided { .. }
            | Self::Ap { .. }
            | Self::Number { .. }
            | Self::Offset { .. }
            | Self::List { .. }
            | Self::Unknown { .. } => None,
        }
    }

    /// The binders of a tuple type. O(1).
    #[must_use]
    pub fn tuple_type(self) -> Option<Binders<'t>> {
        match self {
            Self::TupleType { binders } => Some(binders),
            Self::Variable(..)
            | Self::Mention(..)
            | Self::Sort(..)
            | Self::FunctionType { .. }
            | Self::Function { .. }
            | Self::Application { .. }
            | Self::Sequence { .. }
            | Self::Match(..)
            | Self::Tuple { .. }
            | Self::Projection { .. }
            | Self::Primitive { .. }
            | Self::Cast { .. }
            | Self::Decided { .. }
            | Self::Ap { .. }
            | Self::Number { .. }
            | Self::Offset { .. }
            | Self::List { .. }
            | Self::Unknown { .. } => None,
        }
    }

    /// The fields of a tuple. O(1).
    #[must_use]
    pub fn tuple(self) -> Option<Terms<'t>> {
        match self {
            Self::Tuple { fields } => Some(fields),
            Self::Variable(..)
            | Self::Mention(..)
            | Self::Sort(..)
            | Self::FunctionType { .. }
            | Self::Function { .. }
            | Self::Application { .. }
            | Self::Sequence { .. }
            | Self::Match(..)
            | Self::TupleType { .. }
            | Self::Projection { .. }
            | Self::Primitive { .. }
            | Self::Cast { .. }
            | Self::Decided { .. }
            | Self::Ap { .. }
            | Self::Number { .. }
            | Self::Offset { .. }
            | Self::List { .. }
            | Self::Unknown { .. } => None,
        }
    }

    /// The value a field is read of, and the field. O(1).
    #[must_use]
    pub fn projection(self) -> Option<(Inferable, u32)> {
        match self {
            Self::Projection { value, field } => Some((value, field)),
            Self::Variable(..)
            | Self::Mention(..)
            | Self::Sort(..)
            | Self::FunctionType { .. }
            | Self::Function { .. }
            | Self::Application { .. }
            | Self::Sequence { .. }
            | Self::Match(..)
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::Primitive { .. }
            | Self::Cast { .. }
            | Self::Decided { .. }
            | Self::Ap { .. }
            | Self::Number { .. }
            | Self::Offset { .. }
            | Self::List { .. }
            | Self::Unknown { .. } => None,
        }
    }

    /// The type and the primitive of a call of a primitive. O(1).
    #[must_use]
    pub fn primitive(self) -> Option<(Term, Primitive<Inferables<'t>, Terms<'t>>)> {
        match self {
            Self::Primitive { type_, primitive } => Some((type_, primitive)),
            Self::Variable(..)
            | Self::Mention(..)
            | Self::Sort(..)
            | Self::FunctionType { .. }
            | Self::Function { .. }
            | Self::Application { .. }
            | Self::Sequence { .. }
            | Self::Match(..)
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::Projection { .. }
            | Self::Cast { .. }
            | Self::Decided { .. }
            | Self::Ap { .. }
            | Self::Number { .. }
            | Self::Offset { .. }
            | Self::List { .. }
            | Self::Unknown { .. } => None,
        }
    }

    /// The goal, the locals and the certificate of a decided hole. O(1).
    #[must_use]
    pub fn decided(self) -> Option<(Term, u32, &'t [u32])> {
        match self {
            Self::Decided {
                goal,
                locals,
                certificate,
            } => Some((goal, locals, certificate)),
            Self::Variable(..)
            | Self::Mention(..)
            | Self::Sort(..)
            | Self::FunctionType { .. }
            | Self::Function { .. }
            | Self::Application { .. }
            | Self::Sequence { .. }
            | Self::Match(..)
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::Projection { .. }
            | Self::Primitive { .. }
            | Self::Cast { .. }
            | Self::Ap { .. }
            | Self::Number { .. }
            | Self::Offset { .. }
            | Self::List { .. }
            | Self::Unknown { .. } => None,
        }
    }

    /// The type, the sign and the magnitude of a number. O(1).
    #[must_use]
    pub fn number(self) -> Option<(Term, bool, &'t [u32])> {
        match self {
            Self::Number {
                type_,
                negative,
                magnitude,
            } => Some((type_, negative, magnitude)),
            Self::Variable(..)
            | Self::Mention(..)
            | Self::Sort(..)
            | Self::FunctionType { .. }
            | Self::Function { .. }
            | Self::Application { .. }
            | Self::Sequence { .. }
            | Self::Match(..)
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::Projection { .. }
            | Self::Primitive { .. }
            | Self::Cast { .. }
            | Self::Decided { .. }
            | Self::Ap { .. }
            | Self::Offset { .. }
            | Self::List { .. }
            | Self::Unknown { .. } => None,
        }
    }

    /// The type and the items of a list. O(1).
    #[must_use]
    pub fn list(self) -> Option<(Term, Terms<'t>)> {
        match self {
            Self::List { type_, items } => Some((type_, items)),
            Self::Variable(..)
            | Self::Mention(..)
            | Self::Sort(..)
            | Self::FunctionType { .. }
            | Self::Function { .. }
            | Self::Application { .. }
            | Self::Sequence { .. }
            | Self::Match(..)
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::Projection { .. }
            | Self::Primitive { .. }
            | Self::Cast { .. }
            | Self::Decided { .. }
            | Self::Ap { .. }
            | Self::Number { .. }
            | Self::Offset { .. }
            | Self::Unknown { .. } => None,
        }
    }

    /// An unknown, and how many binders were opened since its scope. O(1).
    #[must_use]
    pub fn unknown(self) -> Option<(U, u32)> {
        match self {
            Self::Unknown { unknown, under } => Some((unknown, under)),
            Self::Variable(..)
            | Self::Mention(..)
            | Self::Sort(..)
            | Self::FunctionType { .. }
            | Self::Function { .. }
            | Self::Application { .. }
            | Self::Sequence { .. }
            | Self::Match(..)
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::Projection { .. }
            | Self::Primitive { .. }
            | Self::Cast { .. }
            | Self::Decided { .. }
            | Self::Ap { .. }
            | Self::Number { .. }
            | Self::Offset { .. }
            | Self::List { .. } => None,
        }
    }

    /// Each part of a term of this form, one level deep, with how many
    /// binders of the term stand around it; `branch_form` opens a branch.
    /// A variable, a mention, a sort and an unknown have none. This is
    /// the one table of the parts of a form: whoever walks terms as
    /// written goes through it, on a stack of its own.
    pub fn parts<'b>(
        self,
        branch_form: impl Fn(Branch) -> BranchForm<'b>,
        part: &mut dyn FnMut(Term, u32),
    ) {
        match self {
            Self::Variable(_) | Self::Mention(..) | Self::Sort(..) | Self::Unknown { .. } => {}
            Self::FunctionType {
                binders,
                result: inside,
                ..
            }
            | Self::Function {
                binders,
                body: inside,
                ..
            } => {
                for position in 0..binders.len() {
                    let binder = binders.get(position);
                    part(binder.type_, position as u32);
                    if let Default::Given(default) = binder.default {
                        part(default, position as u32);
                    }
                }
                part(inside, binders.len() as u32);
            }
            Self::TupleType { binders } => {
                for position in 0..binders.len() {
                    let binder = binders.get(position);
                    part(binder.type_, position as u32);
                    if let Default::Given(default) = binder.default {
                        part(default, position as u32);
                    }
                }
            }
            Self::Application {
                function,
                arguments,
            } => {
                part(function.term(), 0);
                for argument in arguments.iter() {
                    part(argument, 0);
                }
            }
            Self::Sequence { statements, result } => {
                let mut before = 0;
                for statement in statements.iter() {
                    statement.parts(&branch_form, &mut |term, under| part(term, before + under));
                    before += statement.slots();
                }
                part(result, before);
            }
            Self::Match(case) => CaseAt::Match(case).parts(&branch_form, part),
            Self::Tuple { fields } => {
                for field in fields.iter() {
                    part(field, 0);
                }
            }
            Self::Projection { value, .. } => part(value.term(), 0),
            Self::Primitive { type_, primitive } => {
                part(type_, 0);
                primitive.parts(|term| part(term, 0));
            }
            Self::Number { type_, .. } => part(type_, 0),
            Self::Offset { type_, rest, .. } => {
                part(type_, 0);
                part(rest, 0);
            }
            Self::List { type_, items } => {
                part(type_, 0);
                for item in items.iter() {
                    part(item, 0);
                }
            }
            Self::Cast {
                from,
                to,
                proof,
                value,
            } => {
                for term in [from, to, proof.term(), value] {
                    part(term, 0);
                }
            }
            Self::Ap {
                family,
                left,
                right,
                proof,
            } => {
                for term in [family.term(), left, right, proof.term()] {
                    part(term, 0);
                }
            }
            Self::Decided { goal, .. } => part(goal, 0),
        }
    }

    /// The same form for a reader to whom an unknown is a `V`.
    pub fn with_unknown<V>(self, change: impl FnOnce(U) -> V) -> Form<'t, V> {
        match self {
            Self::Variable(index) => Form::Variable(index),
            Self::Mention(target, site) => Form::Mention(target, site),
            Self::Sort(class, site) => Form::Sort(class, site),
            Self::FunctionType {
                kind,
                binders,
                result,
            } => Form::FunctionType {
                kind: kind.with_unknown(change),
                binders,
                result,
            },
            Self::Function {
                kind,
                binders,
                body,
            } => Form::Function {
                kind: kind.with_unknown(change),
                binders,
                body,
            },
            Self::Application {
                function,
                arguments,
            } => Form::Application {
                function,
                arguments,
            },
            Self::Sequence { statements, result } => Form::Sequence { statements, result },
            Self::Match(case) => Form::Match(case),
            Self::TupleType { binders } => Form::TupleType { binders },
            Self::Tuple { fields } => Form::Tuple { fields },
            Self::Projection { value, field } => Form::Projection { value, field },
            Self::Primitive { type_, primitive } => Form::Primitive { type_, primitive },
            Self::Number {
                type_,
                negative,
                magnitude,
            } => Form::Number {
                type_,
                negative,
                magnitude,
            },
            Self::List { type_, items } => Form::List { type_, items },
            Self::Offset { type_, by, rest } => Form::Offset { type_, by, rest },
            Self::Cast {
                from,
                to,
                proof,
                value,
            } => Form::Cast {
                from,
                to,
                proof,
                value,
            },
            Self::Ap {
                family,
                left,
                right,
                proof,
            } => Form::Ap {
                family,
                left,
                right,
                proof,
            },
            Self::Decided {
                goal,
                locals,
                certificate,
            } => Form::Decided {
                goal,
                locals,
                certificate,
            },
            Self::Unknown { unknown, under } => Form::Unknown {
                unknown: change(unknown),
                under,
            },
        }
    }
}

/// A branch, one level deep.
#[derive(Clone, Copy, Debug)]
pub struct BranchForm<'t> {
    /// The fields of the constructor, then the hypotheses.
    pub names: BranchNames<'t>,
    /// The type of each hypothesis, the last names of the branch, under
    /// the names before it.
    pub hypotheses: Terms<'t>,
    /// Under every name.
    pub body: Term,
}

impl<'t> BranchForm<'t> {
    /// How many fields the branch binds: its names that are no
    /// hypotheses.
    #[must_use]
    pub fn fields(self) -> usize {
        self.names.len() - self.hypotheses.len()
    }

    /// The terms the branch holds, each with how many of its names it
    /// stands under: the type of each hypothesis, then the body.
    pub fn parts(self) -> impl Iterator<Item = (Term, u32)> + use<'t> {
        let fields = self.fields() as u32;
        self.hypotheses
            .iter()
            .enumerate()
            .map(move |(position, type_)| (type_, fields + position as u32))
            .chain(std::iter::once((self.body, self.names.len() as u32)))
    }
}

/// The arguments of an application.
#[derive(Clone, Copy, Debug)]
pub struct Terms<'t> {
    pub(crate) words: &'t [u32],
    /// One offset for each term.
    pub(crate) offsets: Offsets<'t>,
}

impl<'t> Terms<'t> {
    #[must_use]
    pub fn len(self) -> usize {
        self.words.len()
    }

    #[must_use]
    pub fn is_empty(self) -> bool {
        self.words.is_empty()
    }

    #[must_use]
    pub fn get(self, index: usize) -> Term {
        self.offsets.term(self.words[index], index)
    }

    pub fn iter(self) -> impl Iterator<Item = Term> + use<'t> {
        (0..self.len()).map(move |index| self.get(index))
    }
}

impl<'t> IntoIterator for Terms<'t> {
    type Item = Term;
    type IntoIter = EachTerm<'t>;

    fn into_iter(self) -> EachTerm<'t> {
        EachTerm {
            terms: self,
            next: 0,
        }
    }
}

/// Each term of a list of them, in order.
#[derive(Clone, Debug)]
pub struct EachTerm<'t> {
    terms: Terms<'t>,
    next: usize,
}

impl Iterator for EachTerm<'_> {
    type Item = Term;

    fn next(&mut self) -> Option<Term> {
        let term = (self.next < self.terms.len()).then(|| self.terms.get(self.next))?;
        self.next += 1;
        Some(term)
    }
}

/// Terms the rules infer, read from a place that holds them: the lists
/// of a primitive (`Primitive`).
#[derive(Clone, Copy, Debug)]
pub struct Inferables<'t>(pub(crate) Terms<'t>);

impl<'t> Inferables<'t> {
    #[must_use]
    pub fn len(self) -> usize {
        self.0.len()
    }

    #[must_use]
    pub fn is_empty(self) -> bool {
        self.0.is_empty()
    }

    pub fn iter(self) -> impl Iterator<Item = Inferable> + use<'t> {
        self.0.iter().map(Inferable::known)
    }
}

impl<'t> IntoIterator for Inferables<'t> {
    type Item = Inferable;
    type IntoIter = std::iter::Map<EachTerm<'t>, fn(Term) -> Inferable>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter().map(Inferable::known)
    }
}

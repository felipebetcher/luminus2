//! The two classes of a term: one whose type the rules find from it
//! (`Inferable`), and one they only check against a type (`Term`).
//!
//! A function is checked against a function type, since its body's type is
//! a value and no term; a tuple against a tuple type, since a later field's
//! type may read an earlier field; and a sequence with a case whose rest
//! is the rest of the sequence against the type of the sequence, which
//! the other branches of the case give. Every other form, a sequence that
//! ends in a case with no rest, a `match`, and a sequence whose result is
//! one, has its type found. Where the rules find the type of a value,
//! the function of a call, the value a field is read of, the scrutinee of a
//! `match`, the value a statement opens or takes apart, the family of an
//! `ap`, the proof a `cast` reads, a part of a primitive but the items of
//! an array and the proof of a list seen as one, and the solution of an
//! unknown, which stands wherever a term does, the builder takes an
//! `Inferable`, and the form read back gives one: so a term copied from
//! one such place to another is one with no question asked.
//!
//! This is the line of Löh, McBride and Swierstra, "A tutorial
//! implementation of a dependently typed lambda calculus" (Fundamenta
//! Informaticae 102, 2010): `ITerm` and `CTerm` are two types, the
//! function of an application is an `ITerm`, an `ITerm` is a `CTerm` by
//! `Inf`, and an annotation `Ann` is the one way back. Dunfield and
//! Krishnaswami, "Bidirectional Typing" (ACM Computing Surveys 54(5),
//! 2021), give the rule it follows, Pfenning's recipe: the principal
//! premise of an elimination is inferred, an introduction is checked.
//! Both recalled, not read again here. Two things differ. A type stays a
//! term of either class: Löh checks a type against `*`, and here the rules
//! check that a type is one by finding its type and asking that it is a
//! sort, since a sort holds its level; a function and a tuple are never a
//! type, and the driver of a finished term refuses a sequence that takes a
//! value apart there. And this term has no annotation form: the annotation is the
//! sequence that binds the term with its type and gives its name,
//! `{ x: T = e; x }`, which `TermBuilder::bound_with_type` alone writes.
//!
//! The class is no word of a node and no table: an `Inferable` is a
//! `Term` that the builder made by a constructor of a form that infers,
//! read from a place that holds one, or found so by `Read::inferable`,
//! which reads its form. An unknown infers where it is open, and its
//! solution is then one (`TermBuilder::solve`); an unknown that stands
//! for a term written under fewer binders (`TermBuilder::standing_here`)
//! is of the class of that term, which it is solved to as it is made, so
//! `Read::inferable` reads it through its solution.
//!
//! Time: `Read::inferable` is a loop down the results of sequences and
//! the solutions of unknowns, O(their statements); the rest is O(1), and
//! an `Inferable` is the `Term` it wraps.

use crate::form::{Case, Form, Read, SequenceStatement, Term};

/// A term whose type the rules find from it (the top of this module).
/// Only this crate makes one: a constructor of a form that infers, a read
/// of a place that holds one, or `Read::inferable`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Inferable(Term);

impl Inferable {
    /// A term this crate knows to infer.
    pub(crate) fn known(term: Term) -> Self {
        Self(term)
    }

    /// The term, which stands wherever a term is checked too.
    #[must_use]
    pub fn term(self) -> Term {
        self.0
    }
}

impl From<Inferable> for Term {
    fn from(inferable: Inferable) -> Self {
        inferable.0
    }
}

/// A class of term: `Term`, which every term is, and `Inferable`. What
/// keeps the form of a term, as moving it to stand under more binders,
/// keeps its class, and says so by this trait, which only this crate
/// implements.
pub trait Checkable: Copy + Into<Term> + sealed::Sealed {}

impl Checkable for Term {}

impl Checkable for Inferable {}

pub(crate) mod sealed {
    use crate::form::Term;

    /// What only this crate makes, so that only it calls `of_same_form`,
    /// though a crate that holds a class may see the method.
    pub struct Token(());

    pub(crate) const TOKEN: Token = Token(());

    /// The class of a term of the same form as one of the class: no crate
    /// but this one implements it or calls it, so none makes a class.
    pub trait Sealed {
        fn of_same_form(term: Term, token: Token) -> Self;
    }

    impl Sealed for Term {
        fn of_same_form(term: Term, _: Token) -> Self {
            term
        }
    }

    impl Sealed for super::Inferable {
        fn of_same_form(term: Term, _: Token) -> Self {
            Self(term)
        }
    }
}

/// The class of a term read by its form (the top of this module): the
/// term as an `Inferable`, or given back where it only checks. A loop
/// down the results of sequences and the solutions of unknowns: O(their
/// statements).
pub(crate) fn inferable<R: Read + ?Sized>(reader: &R, term: Term) -> Result<Inferable, Term> {
    let mut at = term;
    loop {
        match reader.form(at) {
            Form::Function { .. } | Form::Tuple { .. } => return Err(term),
            // A `match`, of the type its motive gives: the one sequence
            // with no result.
            Form::Sequence { result: None, .. } => return Ok(Inferable(term)),
            Form::Sequence {
                statements,
                result: Some(result),
            } => {
                if statements.iter().any(|statement| {
                    matches!(
                        statement,
                        SequenceStatement::Case(Case { rest: Some(_), .. })
                    )
                }) {
                    return Err(term);
                }
                at = result;
            }
            Form::Unknown { unknown, .. } => match reader.solution(unknown) {
                Some(solution) => at = solution,
                None => return Ok(Inferable(term)),
            },
            Form::Variable(_)
            | Form::Mention(..)
            | Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::Application { .. }
            | Form::TupleType { .. }
            | Form::Projection { .. }
            | Form::Primitive { .. }
            | Form::Cast { .. }
            | Form::Decided { .. }
            | Form::Ap { .. }
            | Form::Number { .. }
            | Form::Offset { .. }
            | Form::List { .. } => return Ok(Inferable(term)),
        }
    }
}

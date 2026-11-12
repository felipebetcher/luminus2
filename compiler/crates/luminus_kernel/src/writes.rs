//! The rules only a run that writes its block runs: a value written back
//! where a node states it, a hole, and a part bound in front of the
//! statement in work. `Kernel::admit`'s run does not write, so it reaches
//! none of these, by type (`Writes`).
//!
//! Time: each is O(1) beside the quote of the value it writes back.

use luminus_terms::{Bound, Member, Name, Term, Unknown, Variable};

use crate::action::Verdict;
use crate::check::Check;
use crate::quote::{Escape, Target, quote_naming};
use crate::run::{Refusal, Wrong};
use crate::typed::{Expected, Typed, Writes};
use crate::typing::Sequence;
use crate::value::Value;

/// The statements of a sequence being written, with the binder of each
/// name they bind. Only the rules of a statement add to it.
#[derive(Default, Debug)]
pub struct Statements {
    pub(crate) statements: Vec<Bound>,
    pub(crate) names: Vec<(Variable, Option<Name>)>,
}

impl Statements {
    /// Whether no statement was written.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.statements.is_empty()
    }

    /// A statement a driver wrote itself, while the forms are written by
    /// their rules one at a time. It goes with the last of them.
    #[doc(hidden)]
    pub fn push_written(&mut self, statement: Bound) {
        self.statements.push(statement);
    }

    /// A name a driver bound itself, the same way.
    #[doc(hidden)]
    pub fn push_name(&mut self, variable: Variable, name: Option<Name>) {
        self.names.push((variable, name));
    }

    #[doc(hidden)]
    #[must_use]
    pub fn parts(&self) -> (&[Bound], &[(Variable, Option<Name>)]) {
        (&self.statements, &self.names)
    }
}

impl<'s, R: Writes<'s>> Check<'s, R> {
    /// A new unknown of a type in the scope now, as a term and its value;
    /// whoever runs the rules says what fills it.
    pub(crate) fn unknown_here(&mut self, type_: Value<Unknown>) -> Result<(Unknown, Term), Wrong> {
        let (unknown, term) = self.run.writing().builder.unknown();
        self.run.made_here(unknown, type_);
        Ok((unknown, term))
    }

    /// A value a node states, written back in the scope now: the type of
    /// a statement, a motive, the type of a hypothesis. Where the value
    /// holds an unknown that is not written yet, an unknown stands for
    /// it, and is solved to the value once it can be written.
    ///
    /// # Errors
    ///
    /// What writing the value back refuses.
    #[doc(hidden)]
    pub fn stated_value(
        &mut self,
        value: Value<Unknown>,
        type_: Value<Unknown>,
        naming: &[(crate::value::Local<Unknown>, u32)],
    ) -> Result<Term, Refusal<Unknown>> {
        match quote_naming(self, value, Target::Here, naming, &mut Vec::new()) {
            Ok(term) => Ok(term),
            Err(Escape::Waits(_)) => {
                let (_, term) = self.unknown_here(type_)?;
                let environment = self.run.writing().environment_now();
                let written = self.evaluate(term, environment)?;
                R::stands_for(self, written, value)?;
                Ok(term)
            }
            Err(Escape::Wrong(wrong)) => Err(wrong.into()),
            Err(Escape::OutOfScope | Escape::Occurs) => Err(Wrong::Malformed.into()),
        }
    }

    /// The rule of a hole: a new unknown of the scope now, a term of the
    /// type a rule asked of it, whose solution unification or the end of
    /// its statement gives. O(1).
    ///
    /// # Errors
    ///
    /// None yet: making an unknown refuses nothing.
    pub fn hole(
        &mut self,
        expected: Expected<Unknown>,
    ) -> Result<(Unknown, Typed<Unknown>), Refusal<Unknown>> {
        let (unknown, term) = self.unknown_here(expected.type_())?;
        let environment = self.run.writing().environment_now();
        Ok((unknown, self.assumed(term, expected.type_(), environment)))
    }

    /// The rule of a hole where a type is asked: a new unknown that is
    /// some type. O(1).
    ///
    /// # Errors
    ///
    /// None yet: making an unknown refuses nothing.
    pub fn type_hole(&mut self) -> Result<(Unknown, Typed<Unknown>), Refusal<Unknown>> {
        let any = self.expected(Value::sort(None));
        self.hole(any)
    }

    /// Fills an unknown that stood for a part whose walk waited: the
    /// part, walked in the unknown's scope, is its solution. The type of
    /// the part is the driver's to compare with the unknown's.
    ///
    /// # Errors
    ///
    /// `Misplaced` where the part was not written in the unknown's scope.
    pub fn fill_unknown(
        &mut self,
        unknown: Unknown,
        part: Typed<Unknown>,
    ) -> Result<(), Refusal<Unknown>> {
        if part.depth() != self.run.writing().builder.unknown_depth(unknown) {
            return Err(Wrong::Misplaced.into());
        }
        self.solve_unknown(unknown, part.term());
        Ok(())
    }

    /// A function or a tuple that solves an unknown, as the name of a
    /// sequence that binds it with the type of the unknown, written in
    /// the unknown's scope: an unknown stands wherever a term does, and a
    /// function and a tuple have no type of their own. The type is
    /// written by quote in that scope; where it cannot be, the term is
    /// as it was. O(the type) for a function or a tuple, and nothing
    /// otherwise.
    #[doc(hidden)]
    pub fn bound_with_type(&mut self, unknown: Unknown, term: Term, type_term: Term) -> Term {
        let builder = &mut self.run.writing().builder;
        let depth = builder.unknown_depth(unknown);
        let detached = builder.detach(depth);
        let variable = builder.bind();
        let name = builder.at(depth);
        let statement = Bound::Bind {
            type_: type_term,
            mark: None,
            value: term,
        };
        let bound = builder.sequence(&[statement], &[(variable, None)], name);
        builder.attach(detached);
        bound
    }

    /// A value that is a type, written back and typed by the rules over
    /// the term written, where nothing is counted: what a node needs
    /// where a value is all a driver has, as the type of a binder a
    /// result names by its parameter. The
    /// term is the value written, by quote; its type is what the rules
    /// find of that term, so no type is told. O(the term written).
    ///
    /// # Errors
    ///
    /// What writing the value back refuses, and what the rules refuse of
    /// the term written.
    pub fn written_typed(
        &mut self,
        value: Value<Unknown>,
    ) -> Result<Typed<Unknown>, Refusal<Unknown>> {
        let term = self.stated_value(value, Value::sort(None), &[])?;
        let environment = self.run.writing().environment_now();
        // A type stands where nothing is counted.
        self.enter_erased();
        let typed = self.infer(term, environment);
        self.leave();
        typed
    }

    /// The type of a sequence, which the other branches of a statement
    /// that takes a value apart give: the type expected of it, or, where
    /// none is, an unknown type it then has. The rule of a hole, for the
    /// type of a sequence.
    ///
    /// # Errors
    ///
    /// None yet: making an unknown refuses nothing.
    pub fn sequence_type(
        &mut self,
        sequence: &mut Sequence<Unknown>,
    ) -> Result<Expected<Unknown>, Refusal<Unknown>> {
        if let Some(expected) = sequence.expected() {
            return Ok(expected);
        }
        let (_, term) = self.unknown_here(Value::sort(None))?;
        let environment = self.run.writing().environment_now();
        let type_ = self.evaluate(term, environment)?;
        let expected = self.expected(type_);
        sequence.set_expected(expected);
        Ok(expected)
    }

    /// A value written back as the part a rule asked for at a type: a
    /// parameter a constructor takes from the type expected, a side of a
    /// cast. The term is the value written, by quote; that the value has
    /// the type is what the kernel's walk of the block checks. This is
    /// the one door of the typed terms.
    ///
    /// # Errors
    ///
    /// What writing the value back refuses.
    pub fn written_back(
        &mut self,
        value: Value<Unknown>,
        expected: Expected<Unknown>,
    ) -> Result<Typed<Unknown>, Refusal<Unknown>> {
        let term = self.stated_value(value, expected.type_(), &[])?;
        let environment = self.run.writing().environment_now();
        Ok(self.assumed(term, expected.type_(), environment))
    }

    /// The rule of a part bound in front of the statement in work: a
    /// statement of the sequence that binds a name, unnamed in the
    /// source, to the part, of the type the rule found for it, which the
    /// statement states. The answer is the binding; the name's binder is
    /// open in the writer, and the scope stands inside it.
    ///
    /// # Errors
    ///
    /// `Misplaced`, `Malformed` where the sequence has no name left, and
    /// what writing the type back refuses.
    #[expect(clippy::too_many_arguments, reason = "the parts of the statement")]
    pub fn bind_in_front(
        &mut self,
        sequence: &mut Sequence<Unknown>,
        part: Typed<Unknown>,
        verdict: Verdict,
        members: &[Member],
        name: Option<&str>,
    ) -> Result<Value<Unknown>, Refusal<Unknown>> {
        self.take(&part)?;
        let type_ = part.type_();
        let stated = self.stated_value(type_, Value::sort(None), &[])?;
        let value = self.value(&part)?;
        self.room(sequence, 1);
        let binding =
            self.name_value(sequence.names_mut(), None, type_, value, verdict, members)?;
        let value = self.here(&part);
        sequence.written_mut().statements.push(Bound::Bind {
            type_: stated,
            mark: None,
            value,
        });
        let name = name.map(|name| self.run.writing().builder.name(name));
        self.named_in(sequence, name);
        Ok(binding)
    }
}

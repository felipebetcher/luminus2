//! Memory (`language/memory.md`; `language/compilation.md`, Layout): a
//! record in a cell (`cells.rs`), the layout of a type as data
//! (`layout.rs`, `layout_node.rs`), a value seen through its layout
//! (`rep.rs`) and how one crosses to C (`crossing.rs`).
//!
//! The core reaches these rules by the door alone (`extension.rs`): what
//! a call of `layout`, of `rep`, of `pack` over `unpack` and of `outer`
//! computes to, the type of a term whose form is the address of a field,
//! a cut, a mend, an array or a list seen as an array, and the type of a
//! call of `outer`. Whoever drives the rules from a source, and a subject
//! that stands on this one, call its rules by name.

pub(crate) mod cells;
pub(crate) mod crossing;
pub(crate) mod layout;
pub(crate) mod layout_node;
pub(crate) mod rep;

use luminus_terms::{Form, Known, Read, Term};

use crate::rules::check::Check;
use crate::rules::extension::{Extension, Rule, Rule_};
use crate::rules::run::{Refusal, Run, Wrong};
use crate::rules::typed::Typed;
use crate::rules::typing::Telescope;
use crate::rules::value::{Arguments, Environment, Value};

/// Memory, as the core asks it.
pub struct Memory;

impl<'s, R: Run<'s>> Extension<'s, R> for Memory {
    fn name() -> &'static str {
        "memory"
    }

    fn rules<'a>() -> &'a [Rule_<'s, R>] {
        &[
            Rule_::Computes {
                name: "the layout of a type",
                of: |known| matches!(known, Known::Layout),
                to: |check, member, runs| check.layout_call(member, runs),
            },
            Rule_::Computes {
                name: "a value seen through its layout",
                of: |known| matches!(known, Known::Rep { .. }),
                to: |check, member, runs| check.rep_call(member, runs),
            },
            Rule_::Computes {
                name: "the record a field's address is of",
                of: |known| matches!(known, Known::Outer),
                to: |check, _, runs| check.outer_call(runs),
            },
            Rule_::CallType {
                name: "the type of the record a field's address is of",
                of: |known| matches!(known, Known::Outer),
                is: |check, _, telescope| check.outer_result(telescope),
            },
            Rule_::Types {
                name: "the address of a field",
                form: |form| matches!(form, Form::Field { .. }),
                is: |check, term, environment| check.infer_field(term, environment),
            },
            Rule_::Types {
                name: "the cut of an access by field",
                form: |form| matches!(form, Form::Cut { .. }),
                is: |check, term, environment| check.infer_cut(term, environment),
            },
            Rule_::Types {
                name: "the mend of an access",
                form: |form| matches!(form, Form::Mend { .. }),
                is: |check, term, environment| check.infer_mend(term, environment),
            },
            Rule_::Types {
                name: "an array where code runs",
                form: |form| matches!(form, Form::Array { .. }),
                is: |check, term, environment| check.infer_array(term, environment),
            },
            Rule_::Types {
                name: "a list of cells seen as an array",
                form: |form| matches!(form, Form::Sized { .. }),
                is: |check, term, environment| check.infer_sized(term, environment),
            },
        ]
    }
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// `outer` of the address of a field is the record's address.
    fn outer_call(&mut self, runs: &[Arguments]) -> Result<Option<Value<R::Unknown>>, Wrong> {
        let [run] = runs else {
            return Ok(None);
        };
        if run.count != 4 {
            return Ok(None);
        }
        let field = self
            .state
            .region
            .value(run.start + 2)
            .ok_or(Wrong::Malformed)?;
        let field = self.weak_head(field)?;
        Ok(self.address_of_field(field)?.map(|(record, _)| record))
    }

    /// The type of a call of the member stated `outer`
    /// (`language/memory.md`, The record of a field): the type of the
    /// address `r` whose field its `field` is, in normal form, a `Pointer`
    /// of the record; none for a call of any other member. O(1) beside
    /// reading `field` to its weak head.
    ///
    /// # Errors
    ///
    /// `NotAFieldAddress` where `field` is no address of a field.
    fn outer_result(&mut self, telescope: &Telescope) -> Rule<'s, Value<R::Unknown>, R> {
        let given = self.given(telescope);
        let field = self
            .state
            .region
            .value(given.start + 2)
            .ok_or(Wrong::Malformed)?;
        let field = self.weak_head(field)?;
        let Some((record, _)) = self.address_of_field(field)? else {
            return Err(Wrong::NotAFieldAddress.into());
        };
        match self.type_of_waiting(record)? {
            Some(type_) => Ok(type_),
            None => Err(Wrong::NotAFieldAddress.into()),
        }
    }

    /// The type of an array of a finished term: the type it states,
    /// whose cells are the type it states of them.
    #[inline(never)]
    fn infer_array(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let Form::Array {
            type_,
            cells,
            items,
            repeated,
        } = self.run.root().form(term)
        else {
            return Err(Wrong::Malformed.into());
        };
        let items: Vec<Term> = items.iter().collect();
        let mut stated = [type_, cells].map(|_| Value::sort(None));
        self.enter_type();
        let walked = (|| {
            for (place, written) in [type_, cells].into_iter().enumerate() {
                let sort = self.infer(written, environment)?.type_();
                self.is_sort(sort)?;
                stated[place] = self.evaluate(written, environment)?;
            }
            Ok::<_, Refusal<R::Unknown>>(())
        })();
        self.leave();
        walked?;
        let expected = self.expected(stated[0]);
        self.array(
            Self::read_node(term, environment),
            expected,
            stated[1],
            items.len(),
            repeated,
            |check, position, expected| check.check(items[position], environment, expected.type_()),
        )
    }

    /// The type of a list of cells seen as an array, of a finished term.
    #[inline(never)]
    fn infer_sized(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let Form::Sized {
            type_,
            cells,
            length,
            statement,
        } = self.run.root().form(term)
        else {
            return Err(Wrong::Malformed.into());
        };
        self.sized(
            Self::read_node(term, environment),
            |check| check.infer(type_, environment),
            |check| check.infer(statement, environment),
            |check| check.infer(cells, environment),
            |check, expected| check.check(length, environment, expected.type_()),
        )
    }

    /// The type of the address of a field of a finished term.
    #[inline(never)]
    fn infer_field(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let Form::Field { at, type_, field } = self.run.root().form(term) else {
            return Err(Wrong::Malformed.into());
        };
        let at = self.infer(at, environment)?;
        self.field_address(Self::read_node(term, environment), at, field, |check| {
            check.infer(type_, environment)
        })
    }

    /// The type of a cut of a finished term.
    #[inline(never)]
    fn infer_cut(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let Form::Cut { access, pieces } = self.run.root().form(term) else {
            return Err(Wrong::Malformed.into());
        };
        self.cut(
            Self::read_node(term, environment),
            |check| check.infer(pieces, environment),
            |check| check.infer(access, environment),
        )
    }

    /// The type of a mend of a finished term.
    #[inline(never)]
    fn infer_mend(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let Form::Mend {
            type_,
            shell,
            pieces,
        } = self.run.root().form(term)
        else {
            return Err(Wrong::Malformed.into());
        };
        let pieces: Vec<Term> = pieces.iter().collect();
        self.mend(
            Self::read_node(term, environment),
            |check| check.infer(type_, environment),
            |check| check.infer(shell, environment),
            pieces.len(),
            |check, position| check.infer(pieces[position], environment),
        )
    }
}

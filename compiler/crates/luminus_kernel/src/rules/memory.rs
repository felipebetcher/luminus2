//! Memory (`language/memory.md`; `language/compilation.md`, Layout): a
//! record in a cell (`cells.rs`), the layout of a type as data
//! (`layout.rs`, `layout_node.rs`), a value seen through its layout
//! (`rep.rs`) and how one crosses to C (`crossing.rs`).
//!
//! The engine reaches these rules by the table alone (`extension.rs`).
//! Whoever drives the rules from a source, and a subject that stands on
//! this one, call its rules by name.

pub(crate) mod cells;
pub(crate) mod crossing;
pub(crate) mod layout;
pub(crate) mod layout_node;
pub(crate) mod rep;

use luminus_terms::{Form, Known, KnownKind, Read, Tag, Term};

use crate::rules::check::Check;
use crate::rules::evaluate::Control;
use crate::rules::extension::{Extension, Rule, Table};
use crate::rules::run::{Refusal, Run, Wrong};
use crate::rules::typed::Typed;
use crate::rules::typing::Telescope;
use crate::rules::value::{
    Arguments, CastNode, ClosureNode, Elimination, EliminationKind, Environment, Head, RigidNode,
    Seen, Value,
};

/// The rules of memory.
pub struct Memory;

impl<'s, R: Run<'s>> Extension<'s, R> for Memory {
    const RULES: Table<'s, R> = Table::<'s, R>::of("memory")
        // The address the field is at is entered, with the field
        // waiting for its value.
        .evaluates(
            Tag::Field,
            "the address of a field",
            |state, run, closure| {
                let Form::Field { at, type_, field } = state.form_at(run, closure) else {
                    return Err(Wrong::Malformed);
                };
                let type_ = state.region.closure(ClosureNode {
                    term: type_,
                    ..closure
                });
                Ok(Control::EnterFor(
                    ClosureNode {
                        term: at,
                        ..closure
                    },
                    Elimination::Address(type_, field),
                ))
            },
        )
        // A move of tokens nothing opens.
        .evaluates(
            Tag::Cut,
            "the cut of an access by field",
            |state, _, closure| {
                let closure = state.region.closure(closure);
                Ok(Control::Return(state.region.neutral(
                    Head::Unopened(closure),
                    None,
                    None,
                )))
            },
        )
        .evaluates(Tag::Mend, "the mend of an access", |state, _, closure| {
            let closure = state.region.closure(closure);
            Ok(Control::Return(state.region.neutral(
                Head::Unopened(closure),
                None,
                None,
            )))
        })
        .evaluates(
            Tag::Array,
            "an array where code runs",
            |state, run, closure| state.array_at(run, closure, None).map(Control::Return),
        )
        // A list of cells seen as an array is that list, where a rule
        // that compares opens it: a cast from the array type to itself,
        // which keeps how it was written.
        .evaluates(
            Tag::Sized,
            "a list of cells seen as an array",
            |state, run, closure| {
                let Form::Sized {
                    type_,
                    cells,
                    length,
                    statement,
                } = state.form_at(run, closure)
                else {
                    return Err(Wrong::Malformed);
                };
                let mut part =
                    |term| state.argument(run, closure.instance, term, closure.environment);
                let type_ = part(type_)?;
                let node = CastNode {
                    from: type_,
                    to: type_,
                    value: part(cells)?,
                    proof: Some(part(length)?),
                    seen: Some(Seen::Sized(part(statement)?)),
                };
                Ok(Control::Return(state.region.cast(node)))
            },
        )
        .computes(
            KnownKind::Layout,
            "the layout of a type",
            |door, member, runs| door.engine().layout_call(member, runs),
        )
        .computes(
            KnownKind::Rep,
            "a value seen through its layout",
            |door, member, runs| door.engine().rep_call(member, runs),
        )
        .computes(
            KnownKind::Packing,
            "a value packed and unpacked",
            |door, member, runs| door.engine().packing_call(member, runs),
        )
        .computes(
            KnownKind::Outer,
            "the record a field's address is of",
            |door, _, runs| door.engine().outer_call(runs),
        )
        .call_type(
            KnownKind::Outer,
            "the type of the record a field's address is of",
            |door, _, telescope| door.engine().outer_result(telescope),
        )
        // The address of a field is the address it is of and a step:
        // nothing opens it.
        .spine(
            EliminationKind::Address,
            "two addresses of a field of what waits",
            false,
            |door, left, right, mode| door.engine().same_addressed(left, right, mode),
        )
        .eliminates(
            EliminationKind::Address,
            "the address of a field of an address",
            |state, _, value, elimination| {
                Ok(Control::Return(state.eliminated(value, elimination)?))
            },
        )
        .types(
            Tag::Field,
            "the address of a field",
            |door, term, environment| door.engine().infer_field(term, environment),
        )
        .types(
            Tag::Cut,
            "the cut of an access by field",
            |door, term, environment| door.engine().infer_cut(term, environment),
        )
        .types(
            Tag::Mend,
            "the mend of an access",
            |door, term, environment| door.engine().infer_mend(term, environment),
        )
        .types(
            Tag::Array,
            "an array where code runs",
            |door, term, environment| door.engine().infer_array(term, environment),
        )
        .types(
            Tag::Sized,
            "a list of cells seen as an array",
            |door, term, environment| door.engine().infer_sized(term, environment),
        );
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// `unpack(pack(x))` and `pack(unpack(x))` are `x`: the bits are the
    /// same.
    fn packing_call(
        &mut self,
        member: RigidNode,
        runs: &[Arguments],
    ) -> Result<Option<Value<R::Unknown>>, Wrong> {
        let Some(Known::Packing { packs, .. }) = self.known_name(member.global()) else {
            return Ok(None);
        };
        let [run] = runs else {
            return Ok(None);
        };
        if run.count != 2 {
            return Ok(None);
        }
        let item = self
            .state
            .region
            .value(run.start + 1)
            .ok_or(Wrong::Malformed)?;
        let Value::Rigid(rigid) = self.weak_head(item)? else {
            return Ok(None);
        };
        let inner = self.state.region.rigids[rigid.0];
        let Some(given) = inner.arguments.filter(|given| given.count == 2) else {
            return Ok(None);
        };
        Ok(match self.known_name(inner.global()) {
            Some(Known::Packing { packs: other, .. }) if other != packs => Some(
                self.state
                    .region
                    .value(given.start + 1)
                    .ok_or(Wrong::Malformed)?,
            ),
            _ => None,
        })
    }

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

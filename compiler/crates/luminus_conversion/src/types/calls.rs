//! The type of a call, read in one place (`Check::call_result`), for the
//! rule of a call and for the type of a neutral alike, and the result of
//! `outer` typed as the address of the record whose field it is given.
//!
//! Time: O(the binders of the callee). Space: the values of its result.

use crate::layer::Converting;
use crate::types::telescope::Telescope;
use crate::value::Value;
use luminus_terms::Known;
use luminus_work::for_rules::WorkForRules;
use luminus_work::run::Rule;
use luminus_work::run::Wrong;

impl<'s> Converting<'s> {
    /// The type of a call of `function` whose binders `telescope` was
    /// given: its result, or the address of the record for `outer`. The
    /// rule of a call and whoever reads the type of a call that waits
    /// (`type_of_waiting`) read it here.
    ///
    /// # Errors
    ///
    /// `NotAFieldAddress` where `outer` is given no address of a field.
    pub(crate) fn call_result(&mut self, function: Value, telescope: &Telescope) -> Rule<Value> {
        match self.outer_result(function, telescope)? {
            Some(result) => Ok(result),
            None => Ok(self.result(telescope)?),
        }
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
    // tidy(decides type_of_waiting): the type of a record whose field an address names
    // tidy(as_it_stands): the callee as written: an unknown there is a function the table of
    // instances gives once the arguments are typed, which the call cannot wait for (a finding: the
    // driver would have to ask it again)
    fn outer_result(&mut self, function: Value, telescope: &Telescope) -> Rule<Option<Value>> {
        let Some(rigid) = self
            .evaluating(|machine, work| machine.force(work, function))?
            .as_it_stands()
            .member_applied(self.state().region())
        else {
            return Ok(None);
        };
        let global = rigid.global();
        if self.known_name(global) != Some(Known::Outer) {
            return Ok(None);
        }
        let given = self.given(telescope);
        let field = self
            .state()
            .region()
            .argument(given, 2)
            .ok_or(Wrong::malformed())?;
        let field = self.weak_head(field)?;
        let Some((record, _)) = self.address_of_field(field)? else {
            return Err(Wrong::NotAFieldAddress.into());
        };
        match self.type_of_waiting(record)? {
            Some(type_) => Ok(Some(type_)),
            None => Err(Wrong::NotAFieldAddress.into()),
        }
    }
}

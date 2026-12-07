//! The value in a cell read for its tag (`language/syntax.md`, A `match`
//! on an address; `language/memory.md`, A variant in a cell): the
//! scrutinee of a `match` on an address, `Primitive::Tag`.
//!
//! **The rule.** Its parts are the type it states, the cell's `T`; a
//! token at the cell, looked at and not taken where code runs
//! (`looks.rs`): an access at any part, or a shell where no field covers
//! the tag; and the
//! value `v`, erased, which the token's content is `.Initialized` of,
//! and which is a name, a path or a constructor (`UnnamedInCell`). Its
//! value is `v`, so a `match` on it refines `v` in each branch, and with
//! it every type that names `v`, the token's among them. The `match` is
//! one load of the tag, which the count reads as a value taken apart in
//! the cell (`replay/runs.rs`), not as one out of the program.
//!
//! **What it checks, and what it trusts.** The token's type is
//! `Access(T, p, .Initialized(v), part)`, or `Shell(T, p, .Initialized(v),
//! ...)` where `layout(T)` has a tag at offset 0 that no field covers, or
//! no tag: the niche shape keeps its tag in the bytes of a field, which a
//! cut gives away, and an unknown layout says nothing. It trusts that
//! the load of the tag gives the number of the constructor of `v`: the
//! meaning of an access, and of the shell of a cut
//! (`model/theories/variant_cells.v`, `shell_reads_tag`).
//!
//! This is rustc's `Rvalue::Discriminant` of a place, a read of the
//! enum's tag alone; a field of a variant is a field step at its
//! constructor (`fields.rs`, `FieldAt`), rustc's `Downcast` then `Field`.
//!
//! Time: O(1) beside the comparisons of its parts, and, for a shell,
//! the layout of `T`.

use crate::kernel::typed::TypedPartsForRules;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_use_count::layer::{HoldsCountKept, ReadsCountKept};
use luminus_terms::WrittenPrimitive;

use crate::kernel::layer::Typing;
use crate::kernel::steps::parts::{PartAt, PartStep, Parts};
use crate::kernel::typed::Typed;
use crate::value::Value;
use luminus_rules_block_in_work::builder::Fresh;
use luminus_rules_block_in_work::run::Rule;
use luminus_rules_block_in_work::run::Wrong;
use luminus_rules_layout::{TagBytes, tag_bytes};

impl<'s> Typing<'_, 's> {
    /// The rule of the value in a cell read for its tag: it asks the type
    /// it states, the token it looks at, then the value (`Tag`). O(1).
    pub fn tag(&mut self, node: Fresh) -> PartStep<Tag> {
        self.count_kept_mut().enter_type();
        PartStep::asks(
            self,
            Box::new(Tag {
                node,
                stated: None,
                token: None,
            }),
            PartAt::Any,
        )
    }

    /// The content of a token a tag is read through, against the type it
    /// states: an access to a cell of that type at any part, or a shell
    /// of one whose tag no field covers; `Tag` otherwise.
    fn tag_content(&mut self, token: Value, stated: Value) -> Rule<Value> {
        let (of, content) = match self.access_parts(token)? {
            Some([of, _, content, _]) => (of, content),
            None => match self.shell_parts(token)? {
                Some([of, _, content, .., family]) => {
                    // Only the cut of an access is known to leave the tag
                    // in the cell (`model/README.md`).
                    if !self.shell_of_access(family)?
                        || tag_bytes(&mut self.converting(), of)? != TagBytes::Outside
                    {
                        return Err(Wrong::Tag.into());
                    }
                    (of, content)
                }
                None => return Err(Wrong::Tag.into()),
            },
        };
        self.fits_alone(of, stated)?;
        match self.content_value(content)? {
            Some(Some(value)) => Ok(value),
            _ => Err(Wrong::Tag.into()),
        }
    }
}

/// Which part the rule of a tag asks.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TagPart {
    /// The type of the cell, where nothing is counted.
    Type,
    /// The token at the cell, looked at and not taken.
    Token,
    /// The value in the cell, where nothing is counted.
    Value,
}

/// The rule of a tag in work.
pub struct Tag {
    node: Fresh,
    stated: Option<(Typed, Value)>,
    token: Option<(Typed, Value)>,
}

impl crate::kernel::steps::waiting::sealed::Sealed for Tag {}

impl Parts for Tag {
    type Part = TagPart;
    type Read = ();

    fn asked(&self) -> TagPart {
        match (&self.stated, &self.token) {
            (None, _) => TagPart::Type,
            (Some(_), None) => TagPart::Token,
            (Some(_), Some(_)) => TagPart::Value,
        }
    }

    fn reads<'s>(&self, _check: &mut Typing<'_, 's>, _part: &Typed) -> Rule<()> {
        Ok(())
    }

    /// # Errors
    ///
    /// `NotAType`, `Tag` where the token is no access or shell at the
    /// cell holding a value, or a shell whose tag a field may cover, and
    /// what comparing the value with its content refuses.
    fn taken<'s>(
        mut self: Box<Self>,
        check: &mut Typing<'_, 's>,
        part: Typed,
        (): (),
    ) -> Rule<PartStep<Self>> {
        match self.asked() {
            TagPart::Type => {
                check.take(&part)?;
                check.is_sort(part.type_())?;
                check.count_kept_mut().leave();
                let stated = check.value(&part)?;
                self.stated = Some((part, stated));
                // The token is looked at, and nothing is counted of it
                // where it is written: the look is one event, below.
                check.count_kept_mut().enter_erased();
                Ok(PartStep::asks(check, self, PartAt::Any))
            }
            TagPart::Token => {
                check.take(&part)?;
                check.count_kept_mut().leave();
                // Where code runs the load reads the cell, so its token is
                // in hand there (`looks.rs`); where nothing runs the tag
                // is the value the token's type names, and nothing of the
                // token is read.
                if !check.count_kept().position_here().erased() {
                    let token = check.value(&part)?;
                    check.count_kept_mut().look(vec![token], true);
                }
                let stated = self.stated.as_ref().ok_or(Wrong::malformed())?.1;
                let content = check.tag_content(part.type_(), stated)?;
                self.token = Some((part, content));
                check.count_kept_mut().enter_type();
                Ok(PartStep::asks(check, self, PartAt::Any))
            }
            TagPart::Value => {
                check.take(&part)?;
                check.count_kept_mut().leave();
                let (type_, stated) = self.stated.take().ok_or(Wrong::malformed())?;
                let (token, content) = self.token.take().ok_or(Wrong::malformed())?;
                check.fits_alone(part.type_(), stated)?;
                let value = check.value(&part)?;
                check.fits_alone(content, value)?;
                // Each branch refines the value with its constructor, so
                // the value is a name, a path or a constructor: of any
                // other no branch could say which constructor the cell
                // holds.
                let weak = check.converting().weak_head(value)?;
                let constructor = check.machine.constructor_of(check.writer, weak)?;
                if constructor.is_none() && check.machine.region().path_of(weak).is_none() {
                    return Err(Wrong::UnnamedInCell.into());
                }
                let primitive = WrittenPrimitive::Tag {
                    token: check.here_inferred(&token)?,
                    value: check.here_inferred(&part)?,
                };
                let type_term = check.here(&type_);
                Ok(PartStep::Typed(check.typed(
                    self.node,
                    stated,
                    None,
                    |builder| builder.primitive(type_term, primitive).term(),
                )))
            }
        }
    }
}

//! What an access, a shell and a content are made of, as the cut, the
//! mend and whoever writes them read it (`language/memory.md`, `Access`,
//! The shell):
//! the parts of an access and of a shell, those of a token of a family
//! through an instance, the constructor and the fields of a content,
//! whether a part is the whole, and the pieces a list names.
//!
//! Time: O(1) for each reading beside the head of the value it computes;
//! O(the pieces) for the pieces a list names.

use crate::cells::divided::Shelled;
use crate::kernel::layer::Typing;
use crate::value::Value;
use luminus_rules_block_in_work::run::Rule;
use luminus_rules_block_in_work::run::{Refusal, Wrong};
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::KnownForRules;
use luminus_rules_conversion::rules_only::QuestionsForRules;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_terms::ConstructorNumber;
use luminus_terms::{Known, Memory};
use luminus_values::enumerations::{ContentForm, ListForm, OptionForm};

impl<'s> Typing<'_, 's> {
    /// The cell type, the address, the content and the part of an
    /// access; none for any other type.
    pub fn access_parts(&mut self, type_: Value) -> Rule<Option<[Value; 4]>> {
        Ok(match self.converting().known_applied(type_)? {
            Some((
                Known::Former {
                    memory: Some(Memory::Access),
                    ..
                },
                given,
            )) if given.len() == 4 => Some([given[0], given[1], given[2], given[3]]),
            _ => None,
        })
    }

    /// The parts of a shell: its cell type, address, content, part,
    /// `taken`, `kept` and the family of the token it was cut from; none
    /// for any other type.
    pub fn shell_parts(&mut self, type_: Value) -> Rule<Option<[Value; 7]>> {
        Ok(match self.converting().known_applied(type_)? {
            Some((
                Known::Former {
                    memory: Some(Memory::Shell),
                    ..
                },
                given,
            )) if given.len() == 7 => Some([
                given[0], given[1], given[2], given[3], given[4], given[5], given[6],
            ]),
            _ => None,
        })
    }

    /// The cell type, the address, the content and the part of a token
    /// of `family` (`divided.rs`, `family_whole`), the family of a shell
    /// or of an instance of `Shelled`; none where the family is no former
    /// at its binders or the token is not of it.
    ///
    /// # Errors
    ///
    /// The bound of the check.
    pub fn family_parts(&mut self, family: Value, token: Value) -> Rule<Option<[Value; 4]>> {
        let shelled: Shelled = match self.family(family) {
            Ok(shelled) => shelled,
            Err(Refusal::Wrong(Wrong::Cut)) => return Ok(None),
            Err(refusal) => return Err(refusal),
        };
        match self.family_whole(shelled, token) {
            Ok(parts) => Ok(Some(parts)),
            Err(Refusal::Wrong(Wrong::Cut)) => Ok(None),
            Err(refusal) => Err(refusal),
        }
    }

    /// Whether a shell's family is the one of `Access` (`divided.rs`,
    /// `of_access`): the shell keeps what the cut of an access leaves,
    /// the tag of a variant among it.
    ///
    /// # Errors
    ///
    /// The bound of the check.
    pub fn shell_of_access(&mut self, family: Value) -> Rule<bool> {
        match self.family::<4>(family) {
            Ok(shelled) => Ok(self.of_access(shelled)),
            Err(Refusal::Wrong(Wrong::Cut)) => Ok(false),
            Err(refusal) => Err(refusal),
        }
    }

    /// What a content is: `.Uninitialized` as none, `.Initialized(v)` as
    /// `v`; nothing where it is no constructor.
    pub fn content_value(&mut self, content: Value) -> Result<Option<Option<Value>>, Wrong> {
        let constructed = self.number_and_fields(content)?;
        Ok(
            match constructed.map(|(number, fields)| (ContentForm::of_number(number), fields)) {
                Some((Some(ContentForm::Uninitialized), _)) => Some(None),
                Some((Some(ContentForm::Initialized), fields)) => fields.last().copied().map(Some),
                _ => None,
            },
        )
    }

    /// The number of the constructor a value is of, and its fields; none
    /// where it is no constructor.
    fn number_and_fields(&mut self, value: Value) -> Result<Option<Constructed>, Wrong> {
        let value = self.converting().weak_head(value)?;
        let Some(node) = self.machine.constructor_of(self.writer, value)? else {
            return Ok(None);
        };
        let given = node.fields();
        let mut fields = Vec::with_capacity(given.count() as usize);
        for at in 0..given.count() {
            fields.push(
                self.machine
                    .region()
                    .argument(given, at)
                    .ok_or(Wrong::malformed())?,
            );
        }
        Ok(Some((node.number(), fields)))
    }

    /// Whether a part of a token is the whole: the default the former of
    /// the token gives its part, its first binder of the known `Part`
    /// (`part_binder`). Where the comparison waits it refuses with the
    /// unknown it waits on: "not known to be the whole" is no answer, since
    /// the part may yet be. O(the binders before the part).
    ///
    /// # Errors
    ///
    /// The bound of the check, and the unknown the comparison waits on.
    pub fn is_whole(&mut self, token: Value, part: Value) -> Rule<bool> {
        let Some(rigid) = self
            .converting()
            .settled_head(token)?
            .member_applied(self.machine.region())
        else {
            return Ok(false);
        };
        let Some(arguments) = rigid.arguments() else {
            return Ok(false);
        };
        let declared = self.machine.type_by_rule(self.writer, rigid.global())?;
        let Some((place, _)) = self.converting().part_binder(declared)? else {
            return Ok(false);
        };
        if place >= arguments.count() {
            return Ok(false);
        }
        let mut telescope = self.converting().telescope(declared)?;
        for at in 0..place {
            let given = self
                .machine
                .region()
                .argument(arguments, at)
                .ok_or(Wrong::malformed())?;
            self.converting().give(&mut telescope, given)?;
        }
        let crate::kernel::readback::shape::DefaultShape::Given(whole) =
            self.default_of(&telescope)?
        else {
            return Ok(false);
        };
        match self.converting().compared_as_it_stands(part, whole)? {
            luminus_rules_conversion::comparison::questions::AsItStands::Equal => Ok(true),
            luminus_rules_conversion::comparison::questions::AsItStands::Apart => Ok(false),
            luminus_rules_conversion::comparison::questions::AsItStands::Waits(on) => {
                match on.first() {
                    Some(&unknown) => Err(Refusal::Stuck(unknown)),
                    None => Ok(false),
                }
            }
        }
    }

    /// The tokens a list of `Piece` names, each its type and the token;
    /// none where the list is not written out.
    pub fn named_pieces(&mut self, list: Value) -> Result<Option<Vec<Named>>, Wrong> {
        let mut items = Vec::new();
        let mut at = list;
        loop {
            let constructed = self.number_and_fields(at)?;
            match constructed.map(|(number, fields)| (ListForm::of_number(number), fields)) {
                Some((Some(ListForm::Nil), _)) => return Ok(Some(items)),
                Some((Some(ListForm::Prepend), fields)) if fields.len() >= 2 => {
                    let (item, rest) = (fields[fields.len() - 2], fields[fields.len() - 1]);
                    // A `Piece` is a type of one constructor (`roles.rs`).
                    let Some((ConstructorNumber::ONLY, piece)) = self.number_and_fields(item)?
                    else {
                        return Ok(None);
                    };
                    let [.., type_, token] = piece[..] else {
                        return Ok(None);
                    };
                    items.push((type_, token));
                    at = rest;
                }
                _ => return Ok(None),
            }
        }
    }

    /// The number of the constructor a `kept` of a shell names: none for
    /// `.None`. `Cut` where it is no `Option` of a closed number.
    ///
    /// # Errors
    ///
    /// `Cut`, and the bound of the check.
    pub fn kept_constructor(&mut self, kept: Value) -> Rule<Option<ConstructorNumber>> {
        let constructed = self.number_and_fields(kept)?;
        match constructed.map(|(number, fields)| (OptionForm::of_number(number), fields)) {
            Some((Some(OptionForm::None), _)) => Ok(None),
            Some((Some(OptionForm::Some), fields)) => {
                let number = *fields.last().ok_or(Wrong::Cut)?;
                let words = self
                    .converting()
                    .closed_natural(number)?
                    .ok_or(Wrong::Cut)?;
                Ok(Some(
                    ConstructorNumber::of_natural(&words).ok_or(Wrong::Cut)?,
                ))
            }
            _ => Err(Wrong::Cut.into()),
        }
    }

    /// The constructor a content of a cell of type `of` is at: of its
    /// value, or the one its type leaves; none where it is
    /// `.Uninitialized` or tells none. The mend gives the constructor its
    /// shell was cut at and no other.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and the unknown the type waits on.
    pub fn content_constructor(
        &mut self,
        of: Value,
        held: Value,
    ) -> Rule<Option<ConstructorNumber>> {
        Ok(match self.content_value(held)? {
            Some(Some(value)) => self
                .frame_at(of, Some(value))?
                .map(|frame| frame.constructor),
            _ => None,
        })
    }
}

/// The number of the constructor a value is of, and its arguments.
type Constructed = (ConstructorNumber, Vec<Value>);

/// A token a shell names: its type, and the token.
pub(super) type Named = (Value, Value);

//! The reading of the names the rules know (`statements/known.rs` checks
//! what a block states of them): the role of a member, a member the
//! block in work states it read for a role, a known former applied, and
//! the instance of a judgment at a former: stated by the block, or a
//! field of a key record (`instances_at_field`); and a value of a known
//! former as the program holds it where code runs (`in_hand`).
//!
//! Time: O(1) expected for each read; O(the binders of the instance) for
//! its premises, and O(the fields of the record) for an instance at a
//! field; a step for each item of a list in hand. Space: none, and the
//! items of a list in hand.

use crate::enumerations::{BoundForm, ContentForm, ListForm};
use crate::layer::Converting;
use crate::layer::{Aside as _, Gives};
use crate::rules_only::ConstructorsForRules;
use crate::rules_only::QuestionsForRules;
use crate::rules_only::SitesForRules;
use crate::rules_only::TelescopeForRules;
use crate::rules_only::TypeOfWaitingForRules;
use crate::value::Arguments;
use crate::value::AsItStands;
use crate::value::Elimination;
use crate::value::Environment;
use crate::value::Global;
use crate::value::Head;
use crate::value::Instance;
use crate::value::ListItems;
use crate::value::LiteralNode;
use crate::value::RigidNode;
use crate::value::Value;
use luminus_rules_block_in_work::run::Refusal;
use luminus_rules_block_in_work::run::Rule;
use luminus_rules_block_in_work::run::Wrong;
use luminus_terms::Block;
use luminus_terms::ConstructorNumber;
use luminus_terms::Declaration;
use luminus_terms::Judgment;
use luminus_terms::Known;
use luminus_terms::Member;
use luminus_terms::Operation;
use luminus_terms::Read;
use luminus_terms::Stating;
use luminus_terms::Target;
use luminus_terms::Term;
use luminus_values::value::ValueForm;
use std::sync::Arc;

impl<'s> Converting<'_, 's> {
    /// The name the rules know that the former at the head of a type is
    /// stated to be; none for any other type. O(1) past the head.
    ///
    /// # Errors
    ///
    /// The wait, and the bound of the check.
    pub fn known_head(&mut self, type_: Value) -> Rule<Option<Known>> {
        let settled = self.settled_head(type_)?;
        Ok(self.known_head_of(settled))
    }

    /// The name the rules know that the former at a head read is stated
    /// to be: of a `Settled` head, or of a value read as it stands by a
    /// reader that says so. O(1).
    pub fn known_head_of(&self, head: impl Into<AsItStands>) -> Option<Known> {
        let node = head.into().member_applied(self.machine.region())?;
        self.known_name(node.global())
    }

    /// The premises of an instance of type `type_` at the arguments of
    /// its former: the instance's binders are the former's but its part,
    /// given those arguments, then what it asks, each a judgment at a
    /// type or a fact (`language/tokens.md`, The moves). O(the binders
    /// of the instance).
    ///
    /// # Errors
    ///
    /// `Malformed` where an instance with no binder is at a former with
    /// arguments, and the bound of the check.
    fn premises_at(
        &mut self,
        type_: Value,
        arguments: Arguments,
        part: Option<usize>,
    ) -> Rule<Premises> {
        let mut premises = Vec::new();
        if self.judgment_goal(type_)?.is_none()
            && let Some(_) = self.settled_head(type_)?.function_type()
        {
            let mut telescope = self.telescope(type_)?;
            for position in 0..arguments.count() {
                if Some(position as usize) == part {
                    continue;
                }
                let argument = self.argument_at(arguments, position)?;
                self.give(&mut telescope, argument)?;
            }
            while telescope.given() < telescope.count() {
                let premise = self.parameter(&telescope)?;
                premises.push(match self.judgment_goal(premise)? {
                    Some((judgment, part)) => Premise::Judged(judgment, part),
                    None => Premise::Fact(premise),
                });
                self.bind(&mut telescope)?;
            }
        } else if arguments.count() > u32::from(part.is_some()) {
            return Err(Wrong::malformed().into());
        }
        Ok(premises)
    }

    /// The instances a record holds at its fields for the formers its
    /// other fields are (`language/tokens.md`, The moves: "A field of a
    /// key record whose type is `Fractional` at a sibling field, as
    /// `fractional` of an `Allocator` at `A.Owned`, is the instance at
    /// that field"): of the record `r` a projection `r.f` is of, each
    /// other field whose type, past its binders, is a trait at one family
    /// whose head applies `r.f`, as a field of a class of Lean that is an
    /// instance of another is one at its own projection. The rules read
    /// the one of `Fractional` (`fractional_at_field`), and the search
    /// writes a move through the one of the trait it asks
    /// (`luminus_checker_tokens`, `moves.rs`, `instance_of`). None where
    /// `function` is no projection. O(the fields of the record), each
    /// read past its binders.
    ///
    /// # Errors
    ///
    /// The wait where a head read waits on an unknown, and the bound.
    // tidy(decides type_of_waiting): the record a projection is of, and each other field of it, for
    // the instance at a field
    pub fn instances_at_field(&mut self, function: Value) -> Rule<Vec<FieldInstance>> {
        let mut found = Vec::new();
        let Some(neutral) = self.settled_head(function)?.neutral() else {
            return Ok(found);
        };
        let node = self.machine.region()[neutral];
        let (Some(projected), Some(record)) = (
            node.elimination().and_then(Elimination::projection),
            node.eliminated(),
        ) else {
            return Ok(found);
        };
        let Some(record_type) = self.type_of_waiting(record)? else {
            return Ok(found);
        };
        let Some(fields) = self.record(record_type)?.map(|record| record.fields()) else {
            return Ok(found);
        };
        for field in 0..fields {
            if field == projected {
                continue;
            }
            let value = self.machine.project(self.writer, record, field)?;
            let Some(mut type_) = self.type_of_waiting(value)? else {
                continue;
            };
            while self.settled_head(type_)?.function_type().is_some() {
                let mut telescope = self.telescope(type_)?;
                while telescope.given() < telescope.count() {
                    self.bind(&mut telescope)?;
                }
                type_ = self.result(&telescope)?;
            }
            let Some(node) = self
                .settled_head(type_)?
                .member_applied(self.machine.region())
            else {
                continue;
            };
            let arguments = node.given();
            if arguments.count() != 1 {
                continue;
            }
            let family = self.argument_at(arguments, 0)?;
            let body = self.family_head(family)?;
            let Some((TokenHead::Spine(applied), _)) = self.token_call(body)? else {
                continue;
            };
            if self.converts_as_it_stands(applied, function)? {
                found.push(FieldInstance {
                    record,
                    field,
                    type_,
                });
            }
        }
        Ok(found)
    }

    /// The member the block in work read in the role `stating` of
    /// `named`. It is the one its row answers (`stated.rs`), from the rows
    /// the driver gives; a rule's lemma names itself. The mention is
    /// written once a member, at a site of its own where its block has
    /// levels, and the admission refuses a block that states another
    /// member than a row it asked answers (`Admissions::admit_block`).
    /// O(1) expected.
    fn stated_read(
        &mut self,
        stating: Stating,
        named: Option<(&'s Arc<Block>, Member)>,
    ) -> Result<Option<Term>, Wrong> {
        let member =
            match (stating, named) {
                (Stating::Rule, named) => named,
                _ => self.work.stated_row(
                    luminus_rules_block_in_work::stated::StatedRow::stating(stating, named),
                )?,
            };
        let Some((block, member)) = member else {
            return Ok(None);
        };
        if let Some(mention) = self.writer.stated_read(block, member) {
            return Ok(Some(mention));
        }
        let site = match block.has_levels() {
            true => Some(self.new_site()?),
            false => None,
        };
        Ok(Some(self.writer.state_read(block, member, site)))
    }

    /// The member a row answers, a known name alone, applied to values,
    /// for a run that writes: `Content(held)` and `List(content)`, the
    /// type of the cells of an array of an unknown, which the run writes
    /// into terms, so the mention has a site of its own where its block
    /// has levels. The member is checked to be stated `known`. None
    /// where no member answers. The binders these
    /// take are types, so the application is the raw one, as the rules
    /// apply what they built. O(the values), past evaluating the mention.
    ///
    /// # Errors
    ///
    /// `NoRule` where the member answers the row and is not stated
    /// `known`, and the bound of the check.
    pub(crate) fn library_applied(
        &mut self,
        row: luminus_rules_block_in_work::stated::StatedRow,
        known: Known,
        values: &[Value],
    ) -> Result<Option<Value>, Wrong> {
        let Some((block, member)) = self.work.stated_row(row)? else {
            return Ok(None);
        };
        if block.known(member) != Some(known) {
            return Err(Wrong::NoRule);
        }
        let site = match block.has_levels() {
            true => Some(self.new_site()?),
            false => None,
        };
        let target = self.writer.import_at(block, member, site);
        let root = self.machine.root();
        let mention = self.machine.mention(self.writer, root, target, site)?;
        Ok(Some(self.applied_to(mention, values)?))
    }

    /// A member a rule mentions, at a new site of the block in work where
    /// its block has levels: those levels are then named, and compare
    /// with those of a mention the program writes as two mentions of the
    /// program do (`level.rs`). Under the reading `at` (`State::unsited`)
    /// where its block has no level or is the block in work. O(1).
    pub(super) fn mentioned_here(
        &mut self,
        global: Global,
        at: Instance,
    ) -> Result<crate::value::Mention, Wrong> {
        let block = match self.machine.block_of(global) {
            Some(block) if block.has_levels() => block,
            _ => return Ok(self.machine.unsited(global, at)?),
        };
        let site = self.new_site()?;
        let target = self.writer.import_at(block, global.member(), Some(site));
        let root = self.machine.root();
        Ok(self
            .machine
            .mention_of(self.writer, root, target, Some(site))?)
    }

    /// The known name at the weak head of a value, with its arguments;
    /// none for a value that is no known name applied; the wait where its
    /// head is not known yet.
    ///
    /// # Errors
    ///
    /// The wait, and the bound of the check.
    pub fn known_applied(&mut self, value: Value) -> Rule<Option<KnownApplied>> {
        Ok(self
            .known_member(value)?
            .map(|(known, _, arguments)| (known, arguments)))
    }

    /// The known name at the weak head of a value, with the member it is
    /// and its arguments; none for a value that is no known name applied;
    /// the wait where its head is not known yet. A reader that reads the
    /// member too reads it here, and opens the value once.
    ///
    /// # Errors
    ///
    /// The wait, and the bound of the check.
    fn known_member(&mut self, value: Value) -> Rule<Option<(Known, Global, Vec<Value>)>> {
        let settled = self.settled_head(value)?;
        Ok(self.known_member_of(settled)?)
    }

    /// The known name at a head read, with the member it is and its
    /// arguments: of a `Settled` head, or of a value read as it stands by
    /// a reader that says so. O(the arguments).
    ///
    /// # Errors
    ///
    /// For a value no typed term has.
    pub fn known_member_of(
        &self,
        head: impl Into<AsItStands>,
    ) -> Result<Option<(Known, Global, Vec<Value>)>, Wrong> {
        let Some(rigid) = head.into().member_applied(self.machine.region()) else {
            return Ok(None);
        };
        let Some(known) = self.known_name(rigid.global()) else {
            return Ok(None);
        };
        let given = rigid.given();
        let mut arguments = Vec::with_capacity(given.count() as usize);
        for position in 0..given.count() {
            arguments.push(
                self.machine
                    .region()
                    .argument(given, position)
                    .ok_or(Wrong::malformed())?,
            );
        }
        Ok(Some((known, rigid.global(), arguments)))
    }

    /// The items of a list in hand, in order (`in_hand`).
    fn items_in_hand(&mut self, list: Value) -> Result<Option<Vec<Value>>, Wrong> {
        let mut items = Vec::new();
        let mut at = list;
        loop {
            self.machine.step()?;
            let cell = self.weak_head(at)?;
            if let Some(literal) = cell.as_it_stands_or_fault()?.literal() {
                let region = self.machine.region();
                match region[literal] {
                    LiteralNode::List {
                        items: ListItems::Each(each),
                        ..
                    } => {
                        items.extend(
                            (0..each.count())
                                .filter_map(|position| region.argument(each, position)),
                        );
                        return Ok(Some(items));
                    }
                    LiteralNode::List {
                        items: ListItems::Repeated { item, count },
                        ..
                    } => {
                        let count = region
                            .words(count)
                            .iter()
                            .rev()
                            .fold(0_u64, |count, &word| {
                                count
                                    .saturating_mul(1 << 32)
                                    .saturating_add(u64::from(word))
                            });
                        for _ in 0..count {
                            self.machine.step()?;
                            items.push(item);
                        }
                        return Ok(Some(items));
                    }
                    LiteralNode::Natural { .. }
                    | LiteralNode::Word { .. }
                    | LiteralNode::Offset { .. } => return Ok(None),
                }
            }
            let Some((Known::List, number)) = self.known_constructed(cell)? else {
                return Ok(None);
            };
            match ListForm::of_number(number) {
                Some(ListForm::Nil) => return Ok(Some(items)),
                Some(ListForm::Prepend) => {
                    let Some((_, fields)) = self.machine.taken(self.writer, cell)? else {
                        return Ok(None);
                    };
                    let region = self.machine.region();
                    let fields: Vec<Value> = (0..fields.count())
                        .filter_map(|position| region.argument(fields, position))
                        .collect();
                    let [.., item, rest] = fields[..] else {
                        return Ok(None);
                    };
                    items.push(item);
                    at = rest;
                }
                None => return Ok(None),
            }
        }
    }

    /// Whether a value is the empty list of the known `List`. O(1)
    /// beside its weak head.
    pub fn is_empty_list(&mut self, value: Value) -> Result<bool, Wrong> {
        Ok(self.known_constructed(value)?
            == Some((Known::List, crate::enumerations::ListForm::Nil.number())))
    }

    /// Whether a type is a `type` of two constructors, the first of no
    /// field and the second of one `Natural`: the bound of a mask.
    pub(super) fn is_bound(&mut self, type_: Value) -> Rule<bool> {
        let Some(node) = self
            .settled_head(type_)?
            .member_applied(self.machine.region())
        else {
            return Ok(false);
        };
        if !self
            .machine
            .declaration(self.writer, node.global())
            .and_then(Declaration::former)
            .is_some()
        {
            return Ok(false);
        }
        let constructors = self
            .machine
            .constructor_mentions(self.writer, node.mention());
        // Read through the table of `Bound`, whose role checks the
        // names (`enumerations.rs`).
        if constructors.len() != BoundForm::NAMES.len() {
            return Ok(false);
        }
        let (Some(&above), Some(&at)) = (
            BoundForm::Top.number().item(&constructors),
            BoundForm::At.number().item(&constructors),
        ) else {
            return Ok(false);
        };
        let (above, _) = self.fields_of(node, above)?;
        if above.is_some_and(|telescope| telescope.given() < telescope.count()) {
            return Ok(false);
        }
        let (Some(mut at), _) = self.fields_of(node, at)? else {
            return Ok(false);
        };
        if at.count() - at.given() != 1 {
            return Ok(false);
        }
        let field = self.parameter(&at)?;
        let natural = self.known_head(field)? == Some(Known::Natural);
        self.bind(&mut at)?;
        Ok(natural)
    }
}

/// A premise of an instance of a judgment at its arguments: a judgment at
/// a type, which the walk asks there, or any other proposition, a fact
/// whoever runs the walk holds (`judgment.rs`, `FactAsked`).
#[derive(Clone, Copy, Debug)]
pub enum Premise {
    Judged(Judgment, Value),
    Fact(Value),
}

/// The premises of an instance at a former's arguments, in order.
pub(crate) type Premises = Vec<Premise>;

/// The head of a token type at its last call (`Converting::token_call`):
/// a declared former, or the spine a call applies, as `A.Owned` of an
/// allocator.
#[derive(Clone, Copy)]
pub enum TokenHead {
    Former(RigidNode),
    Spine(Value),
}

/// An instance a record holds at one of its fields
/// (`Converting::instances_at_field`): the record, the number of the
/// field, and its type past its binders, the trait at the family.
#[derive(Clone, Copy)]
pub struct FieldInstance {
    pub record: Value,
    pub field: u32,
    pub type_: Value,
}

/// A known name applied: the name, and its arguments.
type KnownApplied = (Known, Vec<Value>);

/// A value of a ghost former the program holds where code runs
/// (`language/memory.md`, Arrays): a list is an array in hand, its items
/// in order, and a content in hand is the value it holds.
pub enum InHand {
    Items(Vec<Value>),
    Held(Value),
}

/// A member the block in work states it read, and its mention evaluated
/// (`Check::stated_mention`).
type StatedMention = (Global, Value);

/// What of `known.rs` the layers of the rules above conversion run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export
/// it. Each method is written once, in the `impl` below.
pub trait KnownForRules<'s> {
    /// A value of a known former where code runs, as the program holds
    /// it: a `List` and a `Content` are ghost, so a list is an array in
    /// hand, each cell `Prepend` to `Nil` or to a literal list whose items
    /// follow, a repeated item once for each time it repeats; and
    /// `.Initialized` of a value is that value. None for any other value,
    /// and for a list whose end waits. O(the items), a step for each.
    ///
    /// # Errors
    ///
    /// The bound of the check.
    fn in_hand(&mut self, value: Value) -> Result<Option<InHand>, Wrong>;
    /// The known former a value is a constructor of, with the number of
    /// the constructor; none for a value that is no constructor of a
    /// known former. A rule reads which constructor it is through the
    /// table of that former (`luminus_values`, `enumerations.rs`).
    ///
    /// # Errors
    ///
    /// The bound of the check.
    fn known_constructed(
        &mut self,
        value: Value,
    ) -> Result<Option<(Known, ConstructorNumber)>, Wrong>;
    /// The known name a member is stated to be. O(1).
    fn known_name(&self, global: Global) -> Option<Known>;
    /// The place of the part of a former, and its type: its first binder
    /// of the known `Part`, which the search reads as the part of a token
    /// too. O(the binders).
    ///
    /// # Errors
    ///
    /// The bound of the check.
    fn part_binder(&mut self, declared: Value) -> Rule<Option<(u32, Value)>>;
    /// The premises of the instance of `judgment` at the declared former a
    /// type is, at its arguments: each judgment its instance asks, and
    /// the type it asks it of (`Known::Instance`, whose shape gives the
    /// former's binders first, so the instance is applied to the
    /// arguments as they stand). None where the block states no instance:
    /// the former does not have the property. A former of the block in
    /// work has none, since no block before it can declare one. O(the
    /// binders of the instance), past evaluating its mention.
    ///
    /// # Errors
    ///
    /// `NoRule` where the block states another member, `Malformed` where
    /// the instance is not of that shape, and the bound of the check.
    fn instance_premises(&mut self, judgment: Judgment, node: RigidNode) -> Rule<Option<Premises>>;
    /// A token type read at its last call: the declared former it is, or
    /// the spine it applies, as `A.Owned` of an allocator, and its
    /// arguments. None for any other type. O(1) past its weak head.
    ///
    /// # Errors
    ///
    /// The wait where its head waits on an unknown, and the bound.
    fn token_call(&mut self, type_: Value) -> Rule<Option<(TokenHead, Arguments)>>;
    /// The instance of `Fractional` of a token that applies a spine `r.f`
    /// at `arguments`, where a field of `r` is one (`instances_at_field`):
    /// the place of its part, the first binder of the known `Part` of
    /// `r.f` (`part_binder`), and its premises at the arguments but the
    /// part (`premises_at`). So `Splits` holds of the token where they
    /// hold (`judgment.rs`, `waiting`), and the cut below part 1 scales
    /// it (`luminus_rules_typing`, `cut_and_mend.rs`, `part_position`), as of a
    /// declared former by its instance (`instance_premises`). None where
    /// no field is one. O(the fields of `r`), each read past its binders.
    ///
    /// # Errors
    ///
    /// The wait where a head read waits on an unknown, and the bound.
    fn fractional_at_field(
        &mut self,
        function: Value,
        arguments: Arguments,
    ) -> Rule<Option<(u32, Premises)>>;
    /// Whether a member is stated to be `known`, companions aside.
    fn is_known(&self, global: Global, known: fn(Known) -> bool) -> bool;
    /// The operation of a number system a member is stated to be, and
    /// the name its system is stated to be. O(1).
    ///
    /// # Errors
    ///
    /// Where the block names its system wrongly.
    fn operation_of(&mut self, global: Global)
    -> Result<Option<(Operation, Option<Known>)>, Wrong>;
    /// The member a known name names beside itself: `target` is written
    /// in the block of `of`.
    fn companion(&mut self, of: Global, target: Target) -> Result<Global, Wrong>;
    /// A known former alone, as a value: the mention of it by a rule,
    /// read under the reading `at` (`State::unsited`).
    fn known_value(&mut self, global: Global, at: Instance) -> Result<Value, Wrong>;
    /// The member `layout` the block states it read (`Stating::Layout`),
    /// as the call of no type; none where the run plays no `layout`.
    ///
    /// # Errors
    ///
    /// `NoRule` where what is stated is no `layout`, `Unanswered` where
    /// the run plays `layout` and no member before the block does
    /// (`RowsInForce::member`), and the bound of the check.
    fn layout_member(&mut self) -> Result<Option<RigidNode>, Wrong>;
    /// The member the block in work states it read beside its terms in
    /// the role `stating` of the member `member` of `block`, and its
    /// mention evaluated, checked to be stated that role of that member,
    /// so whoever gave it is taken on trust in nothing. None where there
    /// is no such mention. O(1) past evaluating the
    /// mention.
    ///
    /// # Errors
    ///
    /// `NoRule` where the mention is of a member of another role or that
    /// names another member, and the bound of the check.
    fn stated_mention(
        &mut self,
        stating: Stating,
        named: Option<(&'s Arc<Block>, Member)>,
    ) -> Result<Option<StatedMention>, Wrong>;
}

impl<'s> KnownForRules<'s> for Converting<'_, 's> {
    fn in_hand(&mut self, value: Value) -> Result<Option<InHand>, Wrong> {
        let value = self.weak_head(value)?;
        match self.known_constructed(value)? {
            Some((Known::Content, number))
                if ContentForm::of_number(number) == Some(ContentForm::Initialized) =>
            {
                let Some((_, fields)) = self.machine.taken(self.writer, value)? else {
                    return Ok(None);
                };
                let last = fields.count().checked_sub(1);
                Ok(last
                    .and_then(|last| self.machine.region().argument(fields, last))
                    .map(InHand::Held))
            }
            Some((Known::List, _)) => Ok(self.items_in_hand(value)?.map(InHand::Items)),
            _ => Ok(None),
        }
    }

    /// The known former a value is a constructor of, with the number of
    /// the constructor; none for a value that is no constructor of a
    /// known former. A rule reads which constructor it is through the
    /// table of that former (`luminus_values`, `enumerations.rs`).
    fn known_constructed(
        &mut self,
        value: Value,
    ) -> Result<Option<(Known, ConstructorNumber)>, Wrong> {
        // A value is read at its weak head: an argument of a type is
        // suspended until then.
        let value = self.weak_head(value)?;
        let Some(constructor) = self.machine.constructor_of(self.writer, value)? else {
            return Ok(None);
        };
        let former = self
            .machine
            .former_of(self.writer, constructor.global())
            .ok_or(Wrong::malformed())?;
        Ok(self
            .known_name(former)
            .map(|known| (known, constructor.number())))
    }

    fn known_name(&self, global: Global) -> Option<Known> {
        self.machine.known(self.writer, global)
    }

    fn layout_member(&mut self) -> Result<Option<RigidNode>, Wrong> {
        let Some((_, value)) = self.stated_mention(Stating::Layout, None)? else {
            return Ok(None);
        };
        Ok(self
            .weak_head(value)?
            .as_it_stands_or_fault()?
            .member_applied(self.machine.region())
            .map(|rigid| RigidNode::new(rigid.mention(), None)))
    }

    fn part_binder(&mut self, declared: Value) -> Rule<Option<(u32, Value)>> {
        if self.settled_head(declared)?.function_type().is_none() {
            return Ok(None);
        }
        let mut telescope = self.telescope(declared)?;
        let part = self.over_binders(&mut telescope, |check, _, binder| {
            Ok::<_, Refusal>(match check.known_head(binder)? == Some(Known::Part) {
                true => Gives::Stops(binder),
                false => Gives::Variable,
            })
        })?;
        Ok(part.map(|binder| (telescope.given(), binder)))
    }

    // tidy(decides judgment_one_value): a match that names every judgment: which an instance states
    // premises for
    fn instance_premises(&mut self, judgment: Judgment, node: RigidNode) -> Rule<Option<Premises>> {
        let former = node.global();
        let Some(block) = self.machine.block_of(former) else {
            return Ok(None);
        };
        let Some((_, instance)) =
            self.stated_mention(Stating::Instance(judgment), Some((block, former.member())))?
        else {
            return Ok(None);
        };
        // Its type at the reading the block states it read it under.
        let mention = match instance.as_it_stands_or_fault()? {
            ValueForm::Rigid(rigid) => self.machine.region()[rigid].mention(),
            ValueForm::Neutral(neutral) => {
                let head = self.machine.region()[neutral].head();
                match self.machine.region().member_called(head) {
                    Some(mention) => mention,
                    None => return Err(Wrong::malformed().into()),
                }
            }
            ValueForm::Sort(..)
            | ValueForm::Constructed(_)
            | ValueForm::FunctionType(_)
            | ValueForm::Function(_)
            | ValueForm::TupleType(_)
            | ValueForm::Tuple(_)
            | ValueForm::Local(_)
            | ValueForm::Unknown(_)
            | ValueForm::Suspended(_)
            | ValueForm::Over(_)
            | ValueForm::Literal(_) => return Err(Wrong::malformed().into()),
        };
        let type_ = self.machine.declared_type(self.writer, mention)?;
        let arguments = node.given();
        // The instance of `Splits` is of `Fractional`, over the former's
        // binders but its part (`is_instance`).
        let part = match judgment {
            Judgment::Splits => {
                let declared = self.machine.type_by_rule(self.writer, former)?;
                self.part_binder(declared)?
                    .map(|(position, _)| position as usize)
            }
            Judgment::Objective
            | Judgment::Capturable
            | Judgment::NoSize
            | Judgment::Plain
            | Judgment::NoMask
            | Judgment::OneValue
            | Judgment::Depth => None,
        };
        Ok(Some(self.premises_at(type_, arguments, part)?))
    }

    fn token_call(&mut self, type_: Value) -> Rule<Option<(TokenHead, Arguments)>> {
        let settled = self.settled_head(type_)?;
        let region = self.machine.region();
        if let Some(node) = settled.member_applied(region) {
            return Ok(node
                .arguments()
                .map(|arguments| (TokenHead::Former(node), arguments)));
        }
        let Some(neutral) = settled.neutral() else {
            return Ok(None);
        };
        let node = region[neutral];
        let (Some(of), Some(arguments)) = (
            node.of(),
            node.elimination().and_then(Elimination::arguments),
        ) else {
            return Ok(None);
        };
        Ok(Some((TokenHead::Spine(Value::neutral(of)), arguments)))
    }

    // tidy(decides type_of_waiting): the type of a projection, for its part, and of the field that
    // is its instance
    fn fractional_at_field(
        &mut self,
        function: Value,
        arguments: Arguments,
    ) -> Rule<Option<(u32, Premises)>> {
        let Some(declared) = self.type_of_waiting(function)? else {
            return Ok(None);
        };
        let Some((position, _)) = self.part_binder(declared)? else {
            return Ok(None);
        };
        for instance in self.instances_at_field(function)? {
            if self.known_head(instance.type_)? != Some(Known::Fractional) {
                continue;
            }
            let value = self
                .machine
                .project(self.writer, instance.record, instance.field)?;
            let Some(type_) = self.type_of_waiting(value)? else {
                continue;
            };
            let premises = self.premises_at(type_, arguments, Some(position as usize))?;
            return Ok(Some((position, premises)));
        }
        Ok(None)
    }

    fn is_known(&self, global: Global, known: fn(Known) -> bool) -> bool {
        self.known_name(global).is_some_and(known)
    }

    fn operation_of(
        &mut self,
        global: Global,
    ) -> Result<Option<(Operation, Option<Known>)>, Wrong> {
        let Some(Known::Operation { operation, of }) = self.known_name(global) else {
            return Ok(None);
        };
        let of = self.companion(global, of)?;
        Ok(Some((operation, self.known_name(of))))
    }

    fn companion(&mut self, of: Global, target: Target) -> Result<Global, Wrong> {
        Ok(self.machine.companion(self.writer, of, target)?)
    }

    fn known_value(&mut self, global: Global, at: Instance) -> Result<Value, Wrong> {
        let mention = self.machine.unsited(global, at)?;
        Ok(Value::rigid(self.machine.rigid_member(mention)))
    }

    fn stated_mention(
        &mut self,
        stating: Stating,
        named: Option<(&'s Arc<Block>, Member)>,
    ) -> Result<Option<StatedMention>, Wrong> {
        let value = match self.stated_read(stating, named)? {
            None => return Ok(None),
            Some(mention) => self.evaluate(mention, Environment::EMPTY)?,
        };
        // A member alone: a definition waits as its head until opened.
        // A stated mention evaluated, of a block that stood: its head is a
        // member or a definition, read as it stands.
        let found = match value
            .as_it_stands_or_fault()?
            .application(self.machine.region())
        {
            Some(node) => node.global(),
            None => match value.as_it_stands_or_fault()? {
                ValueForm::Neutral(neutral) => {
                    let node = self.machine.region()[neutral];
                    match (node.head(), node.elimination(), node.of()) {
                        (Head::Member(rigid), None, _) => self.machine.region()[rigid].global(),
                        (Head::Definition(mention), None, None) => mention.global(),
                        _ => return Err(Wrong::NoRule),
                    }
                }
                // A member applied is read above.
                ValueForm::Rigid(_)
                | ValueForm::Constructed(_)
                | ValueForm::Sort(..)
                | ValueForm::FunctionType(_)
                | ValueForm::Function(_)
                | ValueForm::TupleType(_)
                | ValueForm::Tuple(_)
                | ValueForm::Local(_)
                | ValueForm::Unknown(_)
                | ValueForm::Suspended(_)
                | ValueForm::Over(_)
                | ValueForm::Literal(_) => return Err(Wrong::NoRule),
            },
        };
        let names = match stating {
            Stating::Rule => Some(found),
            Stating::Instance(_)
            | Stating::View
            | Stating::NaturalOf
            | Stating::IntegerOf
            | Stating::FromBits
            | Stating::RepWord(_)
            | Stating::Fraction
            | Stating::Law(_)
            | Stating::Packing { .. }
            | Stating::Layout
            | Stating::Replicate
            | Stating::Whole
            | Stating::SizeOf => match self.known_name(found).and_then(Known::stating) {
                Some((stated, Some(target))) if stated == stating => {
                    Some(self.companion(found, target)?)
                }
                Some((stated, None)) if stated == stating => None,
                _ => return Err(Wrong::NoRule),
            },
        };
        let same = match (names, named) {
            (Some(names), Some((block, member))) => {
                self.machine
                    .block_of(names)
                    .is_some_and(|of| Arc::ptr_eq(of, block))
                    && names.member() == member
            }
            (None, None) => true,
            _ => false,
        };
        if !same {
            return Err(Wrong::NoRule);
        }
        Ok(Some((found, value)))
    }
}

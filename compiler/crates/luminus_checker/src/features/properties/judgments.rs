//! The judgments read off a type (`language/proofs.md`, `Objective`,
//! `Splits`, `Capturable`, No size, `Valid`; `language/concurrency.md`,
//! Masks), as the walk of its parts reads them (`mod.rs`): a judgment
//! holds of a type where it holds of every part.
//!
//! Each part is asked of the facts first, the whole type first of all: a
//! fact `J(X)` of the judgment, or of one that answers for it, holds at a
//! part that converts with `X`, and the answer names the fact, so that
//! whoever gave the facts knows which were read. Then by its head:
//!
//! - a sort and a function type hold, but what has a byte is no function
//!   type that runs, nor a list of numbers; what is not in the program has
//!   no byte, so `NoSize` holds there and `Plain` fails (`mod.rs`, before
//!   the shape);
//! - a tuple type and a `type` hold where every field of every
//!   constructor does, erased ones too, a `type` of sort `proposition`
//!   with no look inside, but for `Splits`; what is in memory reads only
//!   the constructors that can be built (`mod.rs`, `built`);
//! - a declared former as `Judgment::at_declared` says: by its class, by
//!   the arguments the walk enters, or by an instance the block states it
//!   read (`Known::Instance`), applied to the arguments as they stand,
//!   each premise asked in turn: a judgment at a type, or a fact;
//! - a value that waits holds by the sort it belongs to where that says
//!   it, and by a fact otherwise.
//!
//! The answer is a word: whether it holds, and the facts it read, one bit
//! each. A judgment is one conjunction, so its parts join by `and`, and a
//! cycle is the greatest answer, read before any part is known to fail.
//!
//! Time: O(the facts) comparisons at each part, past the walk. Space:
//! the answer, a word.

use luminus_terms::{AtDeclared, Class, Form, Judgment, Known, Read, Target};

use super::{Next, Property, Shape, Then, Walk};
use crate::convert::{Comparison, Converting};
use crate::evaluate::{Reader, Work};
use crate::values::{Environment, Global, Instance, Node, Source, Value, Values};
use crate::world::Wrong;

/// The number of a judgment among the properties.
pub(super) fn code(judgment: Judgment) -> u8 {
    match judgment {
        Judgment::Objective => 0,
        Judgment::Splits => 1,
        Judgment::Capturable => 2,
        Judgment::NoSize => 3,
        Judgment::Plain => 4,
        Judgment::NoMask => 5,
        Judgment::Depth => 6,
    }
}

pub(super) fn of_code(code: u8) -> Judgment {
    match code {
        0 => Judgment::Objective,
        1 => Judgment::Splits,
        2 => Judgment::Capturable,
        3 => Judgment::NoSize,
        4 => Judgment::Plain,
        5 => Judgment::NoMask,
        _ => Judgment::Depth,
    }
}

/// Whether a judgment holds, and the facts it read: bit 0 says whether
/// it holds, and bit `1 + n` that it read the fact `n`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Judged(u64);

impl Judged {
    pub(crate) const HOLDS: Judged = Judged(1);
    pub(crate) const FAILS: Judged = Judged(0);

    pub(crate) fn word(self) -> u64 {
        self.0
    }

    pub(crate) fn of_word(word: u64) -> Judged {
        Judged(word)
    }

    /// It holds by the fact at `place`. A list of facts longer than a
    /// word names is refused.
    pub(crate) fn holds_by(place: usize) -> Result<Judged, Wrong> {
        let bit = u32::try_from(place + 1).map_err(|_| Wrong::Bound)?;
        Ok(Judged(
            1 | 1u64
                .checked_shl(bit)
                .filter(|_| bit < u64::BITS)
                .ok_or(Wrong::Bound)?,
        ))
    }

    pub(crate) fn holds(self) -> bool {
        self.0 & 1 == 1
    }

    /// Both hold.
    pub(crate) fn and(self, other: Judged) -> Judged {
        if self.holds() && other.holds() {
            Judged(self.0 | other.0)
        } else {
            Judged::FAILS
        }
    }

    /// The places of the facts it read.
    pub(crate) fn read(self) -> impl Iterator<Item = usize> {
        (1..u64::BITS)
            .filter(move |bit| self.0 >> bit & 1 == 1)
            .map(|bit| bit as usize - 1)
    }
}

/// The judgment a goal is at its one argument, at its head or opened to
/// it a step at a time: a call of a definition stated a judgment
/// (`NoSize`, `Plain`) is its goal before it unfolds to what it states.
pub(crate) fn judgment_goal(
    reader: Reader<'_, '_>,
    work: &mut Work<'_>,
    goal: Value,
) -> Result<Option<(Judgment, Value)>, Wrong> {
    let mut value = goal;
    loop {
        if let Some((global, _, arguments)) = reader.applied(value)
            && let [argument] = arguments[..]
            && let Some(judgment) = reader.known(global).and_then(Judgment::of)
        {
            return Ok(Some((judgment, argument)));
        }
        match reader.open(work, value)? {
            Some(next) => value = next,
            None => return Ok(None),
        }
    }
}

impl Walk<'_, '_> {
    /// The first fact that answers the judgment at a part: `J(X)` of the
    /// judgment, or of one that answers for it, with `X` the part.
    pub(super) fn fact_answering(
        &self,
        work: &mut Work<'_>,
        judgment: Judgment,
        part: Value,
    ) -> Result<Option<usize>, Wrong> {
        let facts = self.store().list(self.asked.facts).to_vec();
        for (place, fact) in facts.into_iter().enumerate() {
            if let Some((stated, of)) = judgment_goal(self.reader, work, fact)?
                && judgment.answered_by(stated)
                && self.same(work, of, part)?
            {
                return Ok(Some(place));
            }
        }
        Ok(None)
    }

    /// The first fact whose type is `premise`.
    fn fact_of(&self, work: &mut Work<'_>, premise: Value) -> Result<Option<usize>, Wrong> {
        let facts = self.store().list(self.asked.facts).to_vec();
        for (place, fact) in facts.into_iter().enumerate() {
            if self.same(work, fact, premise)? {
                return Ok(Some(place));
            }
        }
        Ok(None)
    }

    /// Whether two values convert, their levels aside.
    fn same(&self, work: &mut Work<'_>, left: Value, right: Value) -> Result<bool, Wrong> {
        let mut converting = Converting::levels_aside(self.reader);
        match converting.compare(work, self.depth(), left, right, Comparison::Same) {
            Err(Wrong::Missing(_)) => Ok(false),
            answer => answer,
        }
    }

    /// A judgment of a type the walk reads without its parts.
    pub(super) fn judgment_leaf(
        &self,
        work: &mut Work<'_>,
        judgment: Judgment,
        type_: Value,
        shape: Shape,
    ) -> Result<Next, Wrong> {
        let holds = Ok(Next::Answer(Judged::HOLDS.word()));
        let fails = Ok(Next::Answer(Judged::FAILS.word()));
        let of_memory = matches!(judgment, Judgment::NoSize | Judgment::Plain);
        match shape {
            // A function value in the program is a code address, one
            // word, and no list of numbers: what is erased was answered
            // by its class.
            Shape::Function { .. } if of_memory => fails,
            Shape::Sort | Shape::Function { .. } => holds,
            Shape::Declared {
                global,
                instance,
                arguments,
            } => self.declared(work, judgment, (global, instance, arguments)),
            Shape::Ahead { .. } => fails,
            Shape::Waiting | Shape::Branches { .. } => {
                let Some(sort) = self.waiting_sort(work, type_, self.asked.context)? else {
                    return fails;
                };
                let by_sort = match judgment {
                    Judgment::Objective | Judgment::Capturable => sort == Some(Class::Proposition),
                    Judgment::Splits => {
                        matches!(sort, Some(Class::Free | Class::Ghost | Class::Proposition))
                    }
                    Judgment::NoSize => {
                        matches!(
                            sort,
                            Some(Class::Ghost | Class::Tracked | Class::Proposition)
                        )
                    }
                    Judgment::NoMask => matches!(
                        sort,
                        Some(Class::Free | Class::Linear | Class::Ghost | Class::Proposition)
                    ),
                    Judgment::Plain | Judgment::Depth => false,
                };
                if by_sort { holds } else { fails }
            }
            Shape::Tuple(_) | Shape::Former { .. } | Shape::Standing(_) => Err(Wrong::Malformed),
        }
    }

    /// A declared former: by its class, by the arguments the walk enters,
    /// or by the instance the block states it read, and its premises.
    fn declared(
        &self,
        work: &mut Work<'_>,
        judgment: Judgment,
        (global, instance, arguments): (Global, Instance, Values),
    ) -> Result<Next, Wrong> {
        let class = self.stated_class(work, global, instance, arguments)?;
        let asked = match judgment.at_declared(class) {
            AtDeclared::Holds => return Ok(Next::Answer(Judged::HOLDS.word())),
            AtDeclared::Fails => return Ok(Next::Answer(Judged::FAILS.word())),
            AtDeclared::Arguments => return self.contained(work, global, instance, arguments),
            AtDeclared::Instance(asked) => asked,
        };
        let Some(type_) = self.instance_type(work, asked, global)? else {
            return Ok(Next::Answer(Judged::FAILS.word()));
        };
        // The instance at the arguments as they stand; each binder after
        // them is a premise.
        let arguments = self.store().list(arguments).to_vec();
        let head = self.reader.weak_head(work, type_)?;
        let Node::FunctionType { closure, .. } = self.store().node(head) else {
            return if arguments.is_empty() {
                Ok(Next::Answer(Judged::HOLDS.word()))
            } else {
                Err(Wrong::Malformed)
            };
        };
        let count = self.reader.binders(closure);
        if count < arguments.len() {
            return Err(Wrong::Malformed);
        }
        let mut values = arguments;
        let mut context = self.asked.context;
        let mut start = Judged::HOLDS;
        let mut asks = Vec::new();
        for _ in values.len()..count {
            let premise = self.reader.binder_type(work, closure, &values)?;
            match judgment_goal(self.reader, work, premise)? {
                Some((premise_judgment, part)) => {
                    asks.push(self.part(Property::Judgment(premise_judgment), part, context))
                }
                None => match self.fact_of(work, premise)? {
                    Some(place) => start = start.and(Judged::holds_by(place)?),
                    None => return Ok(Next::Answer(Judged::FAILS.word())),
                },
            }
            values.push(self.store().variable(self.world.depth(context)));
            context = self.world.bind(context, premise, None);
        }
        Ok(Next::Ask(
            asks,
            Then::Premises {
                start: start.word(),
            },
        ))
    }

    /// The type of the instance of `judgment` at the declared former
    /// `former` that the block in work states it read, where it states
    /// one: the mention of a member stated `Known::Instance` of that
    /// judgment at that former.
    fn instance_type(
        &self,
        work: &mut Work<'_>,
        judgment: Judgment,
        former: Global,
    ) -> Result<Option<Value>, Wrong> {
        let block = self.world.block;
        let former_block = self.world.source(former.source);
        for &mention in block.rules() {
            let Form::Mention(Target::Imported(import), _) = block.form(mention) else {
                continue;
            };
            let (lemma, member) = block.imported(import);
            let Some(Known::Instance {
                judgment: stated,
                former: target,
            }) = lemma.known(member)
            else {
                continue;
            };
            let (of, named) = match target {
                Target::Own(named) => (lemma, named),
                Target::Imported(import) => lemma.imported(import),
            };
            if stated != judgment
                || named != former.member
                || !std::ptr::eq(std::sync::Arc::as_ptr(of), former_block)
            {
                continue;
            }
            let value = self.reader.evaluate(
                work,
                Source::Work,
                Instance::OWN,
                Environment::EMPTY,
                mention,
            )?;
            let Some((global, instance, arguments)) = self.reader.applied(value) else {
                return Err(Wrong::Malformed);
            };
            if !arguments.is_empty() {
                return Err(Wrong::Malformed);
            }
            return self.declared_type(work, global, instance).map(Some);
        }
        Ok(None)
    }
}

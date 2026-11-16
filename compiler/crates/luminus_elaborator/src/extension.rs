//! The rules the elaborator writes by, beside its walk of the source.
//!
//! An extension of the elaborator is the table of its rules, each under
//! what it is about and with a name: the goal it proves, by the role
//! the head of the goal plays, and the form of the source it writes
//! where a type is expected of it. What a rule writes is a term, which
//! the kernel checks as any other: a rule that errs is refused there.
//!
//! The tables are joined into one when the compiler is built (`RULES`).
//! A goal has one decider, and two for one role refuse the build. A
//! form of the source may be written by more than one extension, as
//! `[a, b]` is a list or an array by the type expected: its rules are
//! asked in the order the tables are joined, and one answers none where
//! the form is not its to write. A rule is found by an index, O(1).

use luminus_kernel::{Expected, Typed};
use luminus_syntax::{Node, NodeKind};
use luminus_terms::Unknown;

use crate::deciders::{Answer, Goal};
use crate::elaboration::{Ck, Elab};
use crate::roles::Role;

/// A decider: a goal to its answer.
pub(crate) type Decider = fn(&mut Ck<'_>, &Goal<'_>) -> Elab<Answer>;

/// A form of the source written at the type expected of it; none where
/// it is not the rule's to write.
pub(crate) type Writer = fn(&mut Ck<'_>, Node, Expected<Unknown>) -> Elab<Option<Typed<Unknown>>>;

/// How many extensions may write one form of the source.
const WRITERS: usize = 2;

/// A rule in the table: whose it is, what it is about, its name, and
/// what runs.
#[derive(Clone, Copy)]
struct Slot<K, F> {
    extension: &'static str,
    about: K,
    name: &'static str,
    rule: F,
}

/// The rules of an extension, or of several.
pub(crate) struct Table {
    extension: &'static str,
    proves: [Option<Slot<Role, Decider>>; Role::COUNT],
    writes: [[Option<Slot<NodeKind, Writer>>; WRITERS]; NodeKind::COUNT],
}

impl Table {
    /// The table of an extension of a name, with no rule yet.
    #[must_use]
    pub(crate) const fn of(extension: &'static str) -> Self {
        Self {
            extension,
            proves: [None; Role::COUNT],
            writes: [[None; WRITERS]; NodeKind::COUNT],
        }
    }

    /// With the decider of the goals whose head plays a role. A second
    /// decider for one role refuses the build, with its name.
    #[must_use]
    pub(crate) const fn proves(self, goal: Role, name: &'static str, rule: Decider) -> Self {
        let extension = self.extension;
        self.proving_slot(Slot {
            extension,
            about: goal,
            name,
            rule,
        })
    }

    /// With a rule that writes a form of the source, asked after those
    /// the table has for the form already.
    #[must_use]
    pub(crate) const fn writes(self, form: NodeKind, name: &'static str, rule: Writer) -> Self {
        let extension = self.extension;
        self.writing_slot(Slot {
            extension,
            about: form,
            name,
            rule,
        })
    }

    /// With the rules of another extension, asked after this one's.
    #[must_use]
    pub(crate) const fn with(mut self, other: Self) -> Self {
        let mut at = 0;
        while at < Role::COUNT {
            if let Some(slot) = other.proves[at] {
                self = self.proving_slot(slot);
            }
            at += 1;
        }
        let mut at = 0;
        while at < NodeKind::COUNT {
            let mut writer = 0;
            while writer < WRITERS {
                if let Some(slot) = other.writes[at][writer] {
                    self = self.writing_slot(slot);
                }
                writer += 1;
            }
            at += 1;
        }
        self
    }

    const fn proving_slot(mut self, slot: Slot<Role, Decider>) -> Self {
        let at = slot.about as usize;
        if self.proves[at].is_some() {
            panic!("{}", slot.name);
        }
        self.proves[at] = Some(slot);
        self
    }

    const fn writing_slot(mut self, slot: Slot<NodeKind, Writer>) -> Self {
        let at = slot.about as usize;
        let mut writer = 0;
        while writer < WRITERS && self.writes[at][writer].is_some() {
            writer += 1;
        }
        if writer == WRITERS {
            panic!("{}", slot.name);
        }
        self.writes[at][writer] = Some(slot);
        self
    }

    /// The decider of the goals whose head plays a role.
    #[inline]
    pub(crate) fn proving(&self, goal: Role) -> Option<Decider> {
        self.proves[goal as usize].map(|slot| slot.rule)
    }

    /// The rules that write a form of the source, in the order they are
    /// asked.
    #[inline]
    pub(crate) fn writing(&self, form: NodeKind) -> impl Iterator<Item = Writer> {
        self.writes[form as usize]
            .iter()
            .flatten()
            .map(|slot| slot.rule)
    }

    /// Every rule of the table.
    fn listed(&self) -> Vec<Listed> {
        let proves = self.proves.iter().flatten().map(|slot| Listed {
            extension: slot.extension,
            question: "proves",
            about: format!("{:?}", slot.about),
            name: slot.name,
        });
        let writes = self.writes.iter().flatten().flatten().map(|slot| Listed {
            extension: slot.extension,
            question: "writes",
            about: format!("{:?}", slot.about),
            name: slot.name,
        });
        proves.chain(writes).collect()
    }
}

/// A rule as `luminus rules` shows it.
pub struct Listed {
    /// The extension the rule is of.
    pub extension: &'static str,
    /// The kind of the rule.
    pub question: &'static str,
    /// What the rule is about.
    pub about: String,
    pub name: &'static str,
}

/// The rules of the elaborator: of every extension, as one table.
pub(crate) static RULES: Table = Table::of("")
    .with(crate::deciders::RULES)
    .with(crate::contents::RULES);

/// Every rule of the elaborator's table.
#[must_use]
pub fn rules() -> Vec<Listed> {
    RULES.listed()
}

/// A form of the source as the first rule that takes it writes it; none
/// where none does.
pub(crate) fn written(
    check: &mut Ck<'_>,
    node: Node,
    expected: Expected<Unknown>,
) -> Elab<Option<Typed<Unknown>>> {
    let form = check.run().statement.kind(node);
    for rule in RULES.writing(form) {
        if let Some(written) = rule(check, node, expected)? {
            return Ok(Some(written));
        }
    }
    Ok(None)
}

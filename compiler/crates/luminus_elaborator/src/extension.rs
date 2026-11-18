//! The rules the elaborator writes by, beside its walk of the source.
//!
//! An extension of the elaborator is the table of its rules, each under
//! what it is about and with a name: the goal it proves, by the role
//! the head of the goal plays, a part of the source whose type it finds,
//! by the kind of its node, and a part it writes where a type is
//! expected of it, by the kind of its node or by the role the head of
//! the type expected plays. What a rule writes is a term, which
//! the kernel checks as any other: a rule that errs is refused there.
//!
//! The tables are joined into one when the compiler is built (`RULES`).
//! A goal has one decider, and two for one role refuse the build. A
//! part where a type is expected is asked of the rules in one order
//! (`written`): those of its form asked first (`Stage::First`), the
//! rule of the role of the head of the type expected, the other rules
//! of its form (`Stage::Form`), and the one rule of a form that no rule
//! takes (`otherwise`). A part whose type is found is asked of the rules
//! of its form in order, and then of the one rule of a form no rule takes
//! (`found`). A form may be written by more than one rule, as
//! `[a, b]` is a list or an array by the type expected: within a stage
//! its rules are asked in the order the tables are joined, and one
//! answers none where the part is not its to write. The walk that asks
//! names no form. A rule is found by an index, O(1), and a form has a
//! few.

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

/// A form of the source with the type found for it; none where it is
/// not the rule's to write.
pub(crate) type Finder = fn(&mut Ck<'_>, Node) -> Elab<Option<Typed<Unknown>>>;

/// How many rules may write one form of the source.
const WRITERS: usize = 6;

/// When a rule of a form is asked, beside the rule of the type expected.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Stage {
    /// Before the rule of the type expected: what the walk does with the
    /// form whatever the type expected is, as wait where it waits.
    First,
    /// After it: the form written at the type expected.
    Form,
}

/// A rule in the table: whose it is, what it is about, its name, and
/// what runs.
#[derive(Clone, Copy)]
struct Slot<K, F> {
    extension: &'static str,
    about: K,
    name: &'static str,
    rule: F,
}

/// A rule of a form and when it is asked.
type Staged = (Stage, Slot<NodeKind, Writer>);

/// The rules of an extension, or of several.
pub(crate) struct Table {
    extension: &'static str,
    proves: [Option<Slot<Role, Decider>>; Role::COUNT],
    writes: [[Option<Staged>; WRITERS]; NodeKind::COUNT],
    expects: [Option<Slot<Role, Writer>>; Role::COUNT],
    otherwise: Option<Slot<(), Writer>>,
    finds: [[Option<Slot<NodeKind, Finder>>; WRITERS]; NodeKind::COUNT],
    otherwise_found: Option<Slot<(), Finder>>,
}

impl Table {
    /// The table of an extension of a name, with no rule yet.
    #[must_use]
    pub(crate) const fn of(extension: &'static str) -> Self {
        Self {
            extension,
            proves: [None; Role::COUNT],
            writes: [[None; WRITERS]; NodeKind::COUNT],
            expects: [None; Role::COUNT],
            otherwise: None,
            finds: [[None; WRITERS]; NodeKind::COUNT],
            otherwise_found: None,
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

    /// With a rule that writes a form of the source, asked after the rule
    /// of the type expected and after those the table has for the form
    /// already.
    #[must_use]
    pub(crate) const fn writes(self, form: NodeKind, name: &'static str, rule: Writer) -> Self {
        self.writes_at(Stage::Form, form, name, rule)
    }

    /// With a rule that writes a form of the source, asked at `stage`
    /// after those the table has for the form there already.
    #[must_use]
    pub(crate) const fn writes_at(
        self,
        stage: Stage,
        form: NodeKind,
        name: &'static str,
        rule: Writer,
    ) -> Self {
        let extension = self.extension;
        self.writing_slot(
            stage,
            Slot {
                extension,
                about: form,
                name,
                rule,
            },
        )
    }

    /// With the rule of a part where the head of the type expected plays
    /// a role, whatever its form. A second for one role refuses the
    /// build.
    #[must_use]
    pub(crate) const fn expects(mut self, head: Role, name: &'static str, rule: Writer) -> Self {
        let at = head as usize;
        if self.expects[at].is_some() {
            panic!("{}", name);
        }
        self.expects[at] = Some(Slot {
            extension: self.extension,
            about: head,
            name,
            rule,
        });
        self
    }

    /// With a rule that finds the type of a form of the source, asked
    /// after those the table has for the form already.
    #[must_use]
    pub(crate) const fn finds(mut self, form: NodeKind, name: &'static str, rule: Finder) -> Self {
        let at = form as usize;
        let mut finder = 0;
        while finder < WRITERS && self.finds[at][finder].is_some() {
            finder += 1;
        }
        if finder == WRITERS {
            panic!("{}", name);
        }
        self.finds[at][finder] = Some(Slot {
            extension: self.extension,
            about: form,
            name,
            rule,
        });
        self
    }

    /// With the rule of a part whose type no other rule finds. A second
    /// refuses the build.
    #[must_use]
    pub(crate) const fn otherwise_found(mut self, name: &'static str, rule: Finder) -> Self {
        if self.otherwise_found.is_some() {
            panic!("{}", name);
        }
        self.otherwise_found = Some(Slot {
            extension: self.extension,
            about: (),
            name,
            rule,
        });
        self
    }

    /// With the rule of a part that no other rule writes. A second
    /// refuses the build.
    #[must_use]
    pub(crate) const fn otherwise(mut self, name: &'static str, rule: Writer) -> Self {
        if self.otherwise.is_some() {
            panic!("{}", name);
        }
        self.otherwise = Some(Slot {
            extension: self.extension,
            about: (),
            name,
            rule,
        });
        self
    }

    /// With the rules of another extension, asked after this one's. It
    /// joins the tables in the constant of the language, where its frame
    /// is the compiler's, not the stack's.
    #[must_use]
    #[allow(clippy::large_unopt_stack_frames)]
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
                if let Some((stage, slot)) = other.writes[at][writer] {
                    self = self.writing_slot(stage, slot);
                }
                writer += 1;
            }
            at += 1;
        }
        let mut at = 0;
        while at < Role::COUNT {
            if let Some(slot) = other.expects[at] {
                self = self.expects(slot.about, slot.name, slot.rule);
            }
            at += 1;
        }
        if let Some(slot) = other.otherwise {
            self = self.otherwise(slot.name, slot.rule);
        }
        let mut at = 0;
        while at < NodeKind::COUNT {
            let mut finder = 0;
            while finder < WRITERS {
                if let Some(slot) = other.finds[at][finder] {
                    self = self.finds(slot.about, slot.name, slot.rule);
                }
                finder += 1;
            }
            at += 1;
        }
        if let Some(slot) = other.otherwise_found {
            self = self.otherwise_found(slot.name, slot.rule);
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

    const fn writing_slot(mut self, stage: Stage, slot: Slot<NodeKind, Writer>) -> Self {
        let at = slot.about as usize;
        let mut writer = 0;
        while writer < WRITERS && self.writes[at][writer].is_some() {
            writer += 1;
        }
        if writer == WRITERS {
            panic!("{}", slot.name);
        }
        self.writes[at][writer] = Some((stage, slot));
        self
    }

    /// The decider of the goals whose head plays a role.
    #[inline]
    pub(crate) fn proving(&self, goal: Role) -> Option<Decider> {
        self.proves[goal as usize].map(|slot| slot.rule)
    }

    /// The rules that write a form of the source at a stage, in the
    /// order they are asked.
    #[inline]
    fn writing(&self, form: NodeKind, stage: Stage) -> impl Iterator<Item = Writer> {
        self.writes[form as usize]
            .iter()
            .flatten()
            .filter(move |(at, _)| *at == stage)
            .map(|(_, slot)| slot.rule)
    }

    /// Every rule of the table.
    fn listed(&self) -> Vec<Listed> {
        let proves = self.proves.iter().flatten().map(|slot| Listed {
            extension: slot.extension,
            question: "proves",
            about: format!("{:?}", slot.about),
            name: slot.name,
        });
        let writes = self
            .writes
            .iter()
            .flatten()
            .flatten()
            .map(|(stage, slot)| Listed {
                extension: slot.extension,
                question: "writes",
                about: format!("{:?} ({stage:?})", slot.about),
                name: slot.name,
            });
        let expects = self.expects.iter().flatten().map(|slot| Listed {
            extension: slot.extension,
            question: "writes where expected",
            about: format!("{:?}", slot.about),
            name: slot.name,
        });
        let otherwise = self.otherwise.iter().map(|slot| Listed {
            extension: slot.extension,
            question: "writes",
            about: "any other form".to_owned(),
            name: slot.name,
        });
        let finds = self.finds.iter().flatten().flatten().map(|slot| Listed {
            extension: slot.extension,
            question: "finds",
            about: format!("{:?}", slot.about),
            name: slot.name,
        });
        let otherwise_found = self.otherwise_found.iter().map(|slot| Listed {
            extension: slot.extension,
            question: "finds",
            about: "any other form".to_owned(),
            name: slot.name,
        });
        proves
            .chain(writes)
            .chain(expects)
            .chain(otherwise)
            .chain(finds)
            .chain(otherwise_found)
            .collect()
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
    .with(crate::contents::RULES)
    .with(crate::expression::RULES)
    .with(crate::expression::FINDS);

/// Every rule of the elaborator's table.
#[must_use]
pub fn rules() -> Vec<Listed> {
    RULES.listed()
}

/// A part of the source at the type expected of it, as the first rule
/// that takes it writes it, in the order of the module's header. Names
/// no form: O(the rules of the form) beside what they do, and the role
/// of the head of the type expected found once, O(1) expected.
pub(crate) fn written(
    check: &mut Ck<'_>,
    node: Node,
    expected: Expected<Unknown>,
) -> Elab<Typed<Unknown>> {
    let form = check.run().statement.kind(node);
    for rule in RULES.writing(form, Stage::First) {
        if let Some(written) = rule(check, node, expected)? {
            return Ok(written);
        }
    }
    if let Some(head) = expected_head(check, expected)?
        && let Some(slot) = RULES.expects[head as usize]
        && let Some(written) = (slot.rule)(check, node, expected)?
    {
        return Ok(written);
    }
    for rule in RULES.writing(form, Stage::Form) {
        if let Some(written) = rule(check, node, expected)? {
            return Ok(written);
        }
    }
    let otherwise = RULES.otherwise.ok_or(luminus_kernel::Wrong::Malformed)?;
    (otherwise.rule)(check, node, expected)?.ok_or_else(|| luminus_kernel::Wrong::Malformed.into())
}

/// A part of the source with the type found for it, as the first rule of
/// its form that takes it finds it, or the rule of a form no rule takes.
/// Names no form: O(the rules of the form) beside what they do.
pub(crate) fn found(check: &mut Ck<'_>, node: Node) -> Elab<Typed<Unknown>> {
    let form = check.run().statement.kind(node);
    for slot in RULES.finds[form as usize].iter().flatten() {
        if let Some(found) = (slot.rule)(check, node)? {
            return Ok(found);
        }
    }
    let otherwise = RULES
        .otherwise_found
        .ok_or(luminus_kernel::Wrong::Malformed)?;
    (otherwise.rule)(check, node)?.ok_or_else(|| luminus_kernel::Wrong::Malformed.into())
}

/// The role the head of the type expected plays, where it is a member
/// that plays one.
fn expected_head(check: &mut Ck<'_>, expected: Expected<Unknown>) -> Elab<Option<Role>> {
    let weak = check.weak_head(expected.type_())?;
    let (luminus_kernel::Shape::Rigid(head, _), _) = check.shape(weak)? else {
        return Ok(None);
    };
    Ok(check.run().played_by(head.block, head.member))
}

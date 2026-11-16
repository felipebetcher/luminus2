//! What the walk reads of where it stands: the values set for the
//! length of a part of the walk, and those that live for one statement.
//!
//! A value set for the length of a part is set by `during` alone, which
//! puts back what stood when the part ends, whatever it answers: no
//! site sets one and forgets it, and no site puts one back by hand. A
//! value is named by its `Slot`, a constant of `Scoped`; several are set
//! together as a tuple of them. The fields are private, so a write by
//! hand does not compile: the rest of the crate reads them, and writes
//! only through `during` and the few operations below, each of which
//! says what kind of state it writes.
//!
//! - A cell of the statement is written once, by the part that states
//!   it (`state_budget`, `state_defining`, `mention_untyped`), and a
//!   memo read off the syntax of the statement is made where first asked
//!   (`uses`, `name_places`). A new statement starts them anew (`start`).
//! - A log of the walk grows and is cut back where the part that made it
//!   ends (`holes_within`).
//! - A clock only advances (`finishing_begins`, `bind_alias`).
//! - The ends handed on to a node are put back by the frame of the part
//!   in work that handed them on (`loops.rs`, `hand_on`), whose scope is
//!   a frame of the context and not a closure.
//!
//! `during` costs O(1) beside the part it runs, and the values set
//! together.

use luminus_kernel::Local;
use luminus_structures::{Map, PersistentMap};
use luminus_syntax::{Node, Statement};
use luminus_terms::{Member, Unknown};

use crate::elaboration::{Ck, Searching};
use crate::names::{Failure, Stands};
use crate::roles::Reading;
use crate::signatures::Item;

/// What lives for the statement in work: `start` makes it anew, so
/// nothing of it outlives its statement.
#[derive(Default)]
pub(crate) struct OfStatement<'s> {
    /// The part in work each block, `match` or loop ends, by its node
    /// (`loops.rs`, `hand_on`).
    ends_at: Map<Node, usize>,
    /// The `type` whose constructors are being written.
    forming: Option<Member>,
    /// Where the binders of the function type whose result is written
    /// next start in the scope: a bare name of that result names one.
    result_parameters: Option<usize>,
    /// Each `_` of the signatures in work that is a binder with no name:
    /// its node, the level of its binder and its variable.
    signature_holes: Vec<(Node, u32, Local<Unknown>)>,
    /// The `n` of `budget(n)` on the statement, which the block states
    /// on what it defines.
    budget: Option<std::num::NonZeroU64>,
    /// Whether the statement is written `#[unfolds_only_when_closed]`,
    /// which the block states on the member it defines.
    only_when_closed: bool,
    /// The member `self` names, inside the function of a definition.
    self_value: Option<Member>,
    /// The function that is the value of a definition whose type is
    /// stated apart: `self` names the definition inside it, as it does
    /// in a function whose signature gives the type.
    self_function: Option<Node>,
    /// The member `Self` names, inside a `type`.
    self_type: Option<Member>,
    /// The label of the function that is the value of the definition in
    /// work, which names the definition anywhere in its body, inside a
    /// lambda or a function written there too (`language/syntax.md`,
    /// Recursion).
    self_label: Option<(&'s str, Member)>,
    /// The binders `Self` is applied to first, inside a `type` a block
    /// binds.
    self_closed: Option<Vec<Item>>,
    /// The binders `self` and the label are applied to first, inside a
    /// function a block binds that is a member of its own (`local.rs`).
    self_value_closed: Option<Vec<Item>>,
    /// The name with no type that the definition in work mentions, and
    /// where it failed where that is another block.
    mentions_untyped: Option<(&'s str, Option<Failure>)>,
    /// What the statement in work does with its locals (`blocks.rs`,
    /// `uses`), read when first asked.
    uses: Option<crate::blocks::Uses<'s>>,
    /// The body of the function in work, while it is walked.
    body: Option<Node>,
    /// Where each name is written in the statement in work, by the place
    /// of its token, read when first asked (`loops.rs`, `read_after`).
    name_places: Option<crate::loops::NamePlaces<'s>>,
    /// The member whose body the statement in work gives.
    defining: Option<Member>,
    /// The definition in work ends (`unify.rs`, `finish`): what is still
    /// open now is open for good.
    finishing: bool,
}

/// What the walk reads of where it stands (the module's header).
pub(crate) struct Scoped<'s> {
    statement: OfStatement<'s>,
    /// The names bound in the blocks around the walk to a module or to a
    /// field of one, each with how many binders stood outside it: such a
    /// name is no local and has no term. A version is kept for each
    /// state, so a walk that waits comes back to the one it stood under.
    alias_versions: Vec<PersistentMap<&'s str, (&'s Stands, u32)>>,
    /// The version in force.
    aliases: u32,
    /// Whether the closure of decided equality is asking the arithmetic
    /// of two numbers (`equality.rs`): that hole does not ask the closure
    /// again.
    closing: bool,
    /// What the outermost goal the driver asks may still spend, with
    /// every goal asked while it is: one budget for the whole question
    /// (`deciders.rs`); none where no goal is asked.
    searching: Option<Searching>,
    /// The role whose expected type the walk reads, where it reads one
    /// (`roles.rs`, `fits_expected`): its names are roles.
    reading_role: Option<Reading>,
    /// How many branches around the walk are for a constructor that does
    /// not fit: an end there is reached by no value (`rows.rs`).
    unreached: u32,
}

/// A value the walk reads, named to be set for the length of a part
/// (`during`). Only this module reaches the value through it.
pub(crate) struct Slot<'s, T>(for<'a> fn(&'a mut Scoped<'s>) -> &'a mut T);

impl<T> Clone for Slot<'_, T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for Slot<'_, T> {}

impl<'s, T> Slot<'s, T> {
    /// The value set to `value`, for `during`.
    pub(crate) fn to(self, value: T) -> Set<'s, T> {
        Set { slot: self, value }
    }
}

/// A slot and the value it holds while a part runs.
pub(crate) struct Set<'s, T> {
    slot: Slot<'s, T>,
    value: T,
}

mod sealed {
    /// Puts each value in its slot and gives back what stood there, in
    /// the same shape: putting that back is the same operation. Outside
    /// this module only `during` runs it.
    pub trait Swap<'s> {
        fn swap(self, scoped: &mut super::Scoped<'s>, by: By) -> Self;
    }

    /// Who may run `Swap`: made in this module alone, so no generic
    /// function of the crate sets a slot without `during`.
    pub struct By(pub(super) ());
}

/// One value or several set together, for the length of a part.
pub(crate) trait Setting<'s>: sealed::Swap<'s> {}

impl<'s, T> sealed::Swap<'s> for Set<'s, T> {
    fn swap(self, scoped: &mut Scoped<'s>, _: sealed::By) -> Self {
        let stood = std::mem::replace((self.slot.0)(scoped), self.value);
        Set {
            slot: self.slot,
            value: stood,
        }
    }
}

impl<'s, T> Setting<'s> for Set<'s, T> {}

macro_rules! settings {
    ($($name:ident),+) => {
        impl<'s, $($name: Setting<'s>),+> sealed::Swap<'s> for ($($name,)+) {
            #[allow(non_snake_case)]
            fn swap(self, scoped: &mut Scoped<'s>, _: sealed::By) -> Self {
                let ($($name,)+) = self;
                ($($name.swap(scoped, sealed::By(())),)+)
            }
        }
        impl<'s, $($name: Setting<'s>),+> Setting<'s> for ($($name,)+) {}
    };
}

settings!(A, B);
settings!(A, B, C);
settings!(A, B, C, D);

/// Runs `inside` with the values of `setting` in their slots, and puts
/// back what stood, whatever `inside` answers: the one place a value of
/// the walk is set for the length of a part. O(1) beside `inside`.
pub(crate) fn during<'s, T>(
    check: &mut Ck<'s>,
    setting: impl Setting<'s>,
    inside: impl FnOnce(&mut Ck<'s>) -> T,
) -> T {
    let stood = sealed::Swap::swap(setting, &mut check.run_mut().scoped, sealed::By(()));
    let answer = inside(check);
    sealed::Swap::swap(stood, &mut check.run_mut().scoped, sealed::By(()));
    answer
}

/// Runs `inside`, and drops the holes of the signatures it wrote: they
/// belong to the binders it walked, which it leaves.
pub(crate) fn holes_within<'s, T>(check: &mut Ck<'s>, inside: impl FnOnce(&mut Ck<'s>) -> T) -> T {
    let holes = check.run().scoped.statement.signature_holes.len();
    let answer = inside(check);
    check
        .run_mut()
        .scoped
        .statement
        .signature_holes
        .truncate(holes);
    answer
}

macro_rules! slots {
    ($($(#[$doc:meta])* $slot:ident $field:ident: $type:ty;)+) => {
        impl<'s> Scoped<'s> {
            $(
                $(#[$doc])*
                pub(crate) const $slot: Slot<'s, $type> =
                    Slot(|scoped| &mut scoped.statement.$field);
            )+
        }
    };
}

slots! {
    /// The `type` whose constructors are being written.
    FORMING forming: Option<Member>;
    /// Where the binders of the function type whose result is written
    /// start in the scope.
    RESULT_PARAMETERS result_parameters: Option<usize>;
    /// The member `self` names.
    SELF_VALUE self_value: Option<Member>;
    /// The function that is the value of a definition stated apart.
    SELF_FUNCTION self_function: Option<Node>;
    /// The member `Self` names.
    SELF_TYPE self_type: Option<Member>;
    /// The label of the function of the definition in work.
    SELF_LABEL self_label: Option<(&'s str, Member)>;
    /// The binders `Self` is applied to first.
    SELF_CLOSED self_closed: Option<Vec<Item>>;
    /// The binders `self` and the label are applied to first.
    SELF_VALUE_CLOSED self_value_closed: Option<Vec<Item>>;
    /// The body of the function in work.
    BODY body: Option<Node>;
}

impl<'s> Scoped<'s> {
    /// What lives for the statement in work, whole: a part walked as a
    /// statement of its own runs with a new one (`roles.rs`, `part_fits`).
    pub(crate) const STATEMENT: Slot<'s, OfStatement<'s>> = Slot(|scoped| &mut scoped.statement);
    /// The version of the names bound to modules in force.
    pub(crate) const ALIASES: Slot<'s, u32> = Slot(|scoped| &mut scoped.aliases);
    /// Whether the closure of decided equality asks the arithmetic.
    pub(crate) const CLOSING: Slot<'s, bool> = Slot(|scoped| &mut scoped.closing);
    /// The budget of the question in work.
    pub(crate) const SEARCHING: Slot<'s, Option<Searching>> = Slot(|scoped| &mut scoped.searching);
    /// The role whose expected type the walk reads.
    pub(crate) const READING_ROLE: Slot<'s, Option<Reading>> =
        Slot(|scoped| &mut scoped.reading_role);
    /// How many branches around the walk no value reaches.
    pub(crate) const UNREACHED: Slot<'s, u32> = Slot(|scoped| &mut scoped.unreached);

    pub(crate) fn new() -> Self {
        Self {
            statement: OfStatement::default(),
            alias_versions: vec![PersistentMap::new()],
            aliases: 0,
            closing: false,
            searching: None,
            reading_role: None,
            unreached: 0,
        }
    }

    /// A new statement: nothing of the last one stands.
    pub(crate) fn start(&mut self) {
        self.statement = OfStatement::default();
        self.alias_versions.truncate(1);
        self.aliases = 0;
    }

    /// The walk stands in another statement of the block: none of what
    /// was read off the syntax of the one before, whose nodes are
    /// numbered in that statement.
    pub(crate) fn forget_syntax(&mut self) {
        self.statement.uses = None;
        self.statement.name_places = None;
        self.statement.ends_at = Map::default();
    }

    pub(crate) fn forming(&self) -> Option<Member> {
        self.statement.forming
    }

    pub(crate) fn result_parameters(&self) -> Option<usize> {
        self.statement.result_parameters
    }

    pub(crate) fn self_value(&self) -> Option<Member> {
        self.statement.self_value
    }

    pub(crate) fn self_function(&self) -> Option<Node> {
        self.statement.self_function
    }

    pub(crate) fn self_type(&self) -> Option<Member> {
        self.statement.self_type
    }

    pub(crate) fn self_label(&self) -> Option<(&'s str, Member)> {
        self.statement.self_label
    }

    pub(crate) fn self_closed(&self) -> Option<&Vec<Item>> {
        self.statement.self_closed.as_ref()
    }

    pub(crate) fn self_value_closed(&self) -> Option<&Vec<Item>> {
        self.statement.self_value_closed.as_ref()
    }

    pub(crate) fn body(&self) -> Option<Node> {
        self.statement.body
    }

    pub(crate) fn defining(&self) -> Option<Member> {
        self.statement.defining
    }

    pub(crate) fn budget(&self) -> Option<std::num::NonZeroU64> {
        self.statement.budget
    }

    pub(crate) fn only_when_closed(&self) -> bool {
        self.statement.only_when_closed
    }

    pub(crate) fn mentions_untyped(&self) -> Option<&(&'s str, Option<Failure>)> {
        self.statement.mentions_untyped.as_ref()
    }

    pub(crate) fn finishing(&self) -> bool {
        self.statement.finishing
    }

    pub(crate) fn aliases(&self) -> u32 {
        self.aliases
    }

    pub(crate) fn closing(&self) -> bool {
        self.closing
    }

    pub(crate) fn searching(&self) -> Option<Searching> {
        self.searching
    }

    /// The budget of the question in work, which a goal spends.
    pub(crate) fn searching_mut(&mut self) -> Option<&mut Searching> {
        self.searching.as_mut()
    }

    pub(crate) fn reading_role(&self) -> Option<&Reading> {
        self.reading_role.as_ref()
    }

    /// The role read, where a role it names is noted (`roles.rs`).
    pub(crate) fn reading_role_mut(&mut self) -> Option<&mut Reading> {
        self.reading_role.as_mut()
    }

    pub(crate) fn unreached(&self) -> u32 {
        self.unreached
    }

    pub(crate) fn signature_holes(&self) -> &[(Node, u32, Local<Unknown>)] {
        &self.statement.signature_holes
    }

    /// A `_` of a signature in work that is a binder with no name, until
    /// the part that walks its binders ends (`holes_within`).
    pub(crate) fn signature_hole(&mut self, hole: (Node, u32, Local<Unknown>)) {
        self.statement.signature_holes.push(hole);
    }

    /// The statement is written `budget(n)`.
    pub(crate) fn state_budget(&mut self, budget: std::num::NonZeroU64) {
        self.statement.budget = Some(budget);
    }

    /// The statement is written `#[unfolds_only_when_closed]`.
    pub(crate) fn state_only_when_closed(&mut self) {
        self.statement.only_when_closed = true;
    }

    /// The member whose body the statement gives.
    pub(crate) fn state_defining(&mut self, member: Member) {
        self.statement.defining = Some(member);
    }

    /// The first name with no type the definition in work mentions.
    pub(crate) fn mention_untyped(&mut self, written: &'s str, failure: Option<Failure>) {
        self.statement
            .mentions_untyped
            .get_or_insert((written, failure));
    }

    /// The definition in work ends: from here to the end of the
    /// statement, what is still open is open for good.
    pub(crate) fn finishing_begins(&mut self) {
        self.statement.finishing = true;
    }

    /// What the statement does with its locals, read when first asked.
    pub(crate) fn uses(&mut self, statement: Statement<'s>) -> &crate::blocks::Uses<'s> {
        self.statement
            .uses
            .get_or_insert_with(|| crate::blocks::uses(statement))
    }

    /// Where each name is written in the statement, read when first
    /// asked.
    pub(crate) fn name_places(
        &mut self,
        statement: Statement<'s>,
    ) -> &crate::loops::NamePlaces<'s> {
        self.statement
            .name_places
            .get_or_insert_with(|| crate::loops::places_of(statement))
    }

    /// The part in work the node ends, where it was handed one.
    pub(crate) fn ends_at(&self, node: Node) -> Option<usize> {
        self.statement.ends_at.get(&node).copied()
    }

    /// The node ends the part in work `ends`, and what it ended before,
    /// which the frame of that part puts back when it ends.
    pub(crate) fn hand_on(&mut self, node: Node, ends: usize) -> Option<usize> {
        self.statement.ends_at.insert(node, ends)
    }

    /// The node ends again what it ended before the part that handed it
    /// on (`hand_on`).
    pub(crate) fn hand_back(&mut self, node: Node, before: Option<usize>) {
        match before {
            Some(before) => self.statement.ends_at.insert(node, before),
            None => self.statement.ends_at.remove(&node),
        };
    }

    /// What a name of the block in work bound to a module stands for,
    /// with how many binders stood outside it.
    pub(crate) fn alias(&self, name: &'s str) -> Option<&(&'s Stands, u32)> {
        self.alias_versions[self.aliases as usize].get(&name)
    }

    /// Binds a name to what a path through a module ends in, from here
    /// to the end of the block: a new version, in force.
    pub(crate) fn bind_alias(&mut self, name: &'s str, stands: &'s Stands, outside: u32) {
        let version = self.alias_versions[self.aliases as usize].with(name, (stands, outside));
        self.alias_versions.push(version);
        self.aliases = self.alias_versions.len() as u32 - 1;
    }
}

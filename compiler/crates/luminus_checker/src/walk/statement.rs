//! What the walk holds for the statement in work, a part of the walk's
//! root (`root.rs`): where the binders of the result written next start,
//! the part in work each block, `match` or loop ends, the holes of the
//! signatures in work, what `self`, `Self` and the label name, the body of
//! the function in work and of `main`, the member whose body the
//! statement gives, and what is read of the statement when first asked.
//! A field a walk sets for its own extent is a setting of this module
//! (`luminus_structures`, `setting.rs`); the others are written by its
//! methods.
//!
//! **An attempt.** What a walk may change inside one is marked by what
//! it was, the ends by their trail and the holes by their length; what is
//! read of the statement as written no attempt changes. O(1) to mark,
//! O(what changed) to take back.

use crate::walk::root::Walking;
use luminus_abstract_syntax::Node;
use luminus_rules::terms::Member;
use luminus_structures::TrailedMap;

/// What the walk holds for the statement in work, beside what the state
/// read of it (`luminus_checker_state`, `checker.rs`, `StatementFacts`):
/// `start_statement` makes it anew, so nothing of it outlives its
/// statement.
#[derive(Default)]
pub(crate) struct StatementWalk<'s> {
    /// Where the binders of the function type whose result is written
    /// next start in the scope: a bare name of that result names one, and
    /// the binders of that result take it (`signatures.rs`,
    /// `SourceBinders`).
    result_parameters: Option<usize>,
    /// The part in work each block, `match` or loop ends, by its node
    /// (`writes.rs`, `hand_on`).
    // tidy(table): no answer: the part in work each block, `match` or loop ends, by its node
    ends_at: TrailedMap<Node, usize>,
    /// Each `_` of the signatures in work that is a binder with no name:
    /// its node, the level of its binder and its variable.
    signature_holes: Vec<(Node, u32, luminus_rules::Local)>,
    /// The function that is the value of a definition whose type is
    /// stated apart: `self` names the definition inside it, as it does
    /// in a function whose signature gives the type.
    self_function: Option<Node>,
    /// Where the body of `main` of a root module begins in the scope,
    /// while the block in work is that body: a path that leaves it to
    /// there or below leaves `main`, and leaves what `main` may leave
    /// (`root_module.rs`, `left`). A block inside the body sets none: it
    /// opens at the same depth where nothing is bound before it, and a
    /// path that leaves it goes on in the body.
    main_body: Option<usize>,
    /// The label of the function that is the value of the definition in
    /// work, which names the definition anywhere in its body, inside a
    /// lambda or a function written there too (`language/syntax.md`,
    /// Recursion).
    self_label: Option<(&'s str, Member)>,
    /// The binders `Self` is applied to first, inside a `type` a block
    /// binds.
    self_closed: Option<Vec<luminus_checker_asking::function_drivers::Item>>,
    /// The binders `self` and the label are applied to first, inside a
    /// function a block binds that is a member of its own (`local.rs`).
    self_value_closed: Option<Vec<luminus_checker_asking::function_drivers::Item>>,
    /// What the statement in work does with its locals (`luminus_names`, `blocks.rs`,
    /// `uses`), read when first asked.
    uses: Option<luminus_names::blocks::Uses<'s>>,
    /// The body of the function in work, while it is walked.
    body: Option<Node>,
    /// Where each name is written in the statement in work, by the place
    /// of its token, read when first asked (`writes.rs`, `read_after`).
    // tidy(table): an answer read again: where each name is written in the statement in work and
    // the parent of each node, read off the statement as written, which no step of the walk
    // changes; dropped when the walk stands in another statement (`walked_again.rs`, `in_statement`)
    name_places: Option<crate::writes::NamePlaces<'s>>,
    /// The member whose body the statement in work gives.
    defining: Option<Member>,
    /// The type a part that writes locals bound outside it gave its value
    /// against the type expected of it, read over those locals as the part
    /// leaves them, by the part's node: the binding whose value the part
    /// is binds its name at that type (`writes.rs`, `writing_part`;
    /// `binding.rs`, `bind_with`).
    read_after: Option<(Node, luminus_rules::Expected)>,
    /// Whether the statement ended next is the value of an end of a path
    /// whose ends meet (`meeting.rs`, `named_value`; `path_end.rs`,
    /// `name`): nothing after it reads what it waits on.
    value_of_an_end: bool,
    /// The part that is the value of a name whose type is read where the
    /// name comes into scope, after the part, by its node, for the extent
    /// of the walk of that value (`writes.rs`, `Reading`): set where the
    /// value is handed its type, by the binding and by an end.
    typed_after: Option<Node>,
}

type Items = Vec<luminus_checker_asking::function_drivers::Item>;

/// What a walk reads of the statement in work that a walk around it may
/// have set for its own extent (`luminus_structures`, `setting.rs`).
impl<'s> StatementWalk<'s> {
    pub(crate) fn result_parameters(&self) -> Option<usize> {
        self.result_parameters
    }

    /// Takes where the binders of the result written next start: the
    /// binders of that result read it once (`signatures.rs`,
    /// `SourceBinders`).
    pub(crate) fn take_result_parameters(&mut self) -> Option<usize> {
        self.result_parameters.take()
    }

    pub(crate) fn self_function(&self) -> Option<Node> {
        self.self_function
    }

    /// The part at `node` gave its value the type expected of it read
    /// as it leaves the locals it writes.
    pub(crate) fn read_after(&mut self, node: Node, read: luminus_rules::Expected) {
        self.read_after = Some((node, read));
    }

    /// The type the part at `node` gave its value, read as it leaves the
    /// locals it writes, where it is the part the walk just gave.
    pub(crate) fn take_read_after(&mut self, node: Node) -> Option<luminus_rules::Expected> {
        match self.read_after.take() {
            Some((part, read)) if part == node => Some(read),
            Some(_) | None => None,
        }
    }

    pub(crate) fn main_body(&self) -> Option<usize> {
        self.main_body
    }

    pub(crate) fn self_label(&self) -> Option<(&'s str, Member)> {
        self.self_label
    }

    pub(crate) fn self_closed(&self) -> Option<&Items> {
        self.self_closed.as_ref()
    }

    pub(crate) fn self_value_closed(&self) -> Option<&Items> {
        self.self_value_closed.as_ref()
    }

    pub(crate) fn body(&self) -> Option<Node> {
        self.body
    }

    pub(crate) fn value_of_an_end(&self) -> bool {
        self.value_of_an_end
    }

    pub(crate) fn typed_after(&self) -> Option<Node> {
        self.typed_after
    }

    /// What `self` and its label name in the definition the statement in
    /// work gives, from here to the end of the statement, whose start
    /// names nothing again (`definition.rs`). A walk that names another
    /// for its own extent is given its setting (`SelfFunction`, `SelfLabel`).
    pub(crate) fn name_definition(
        &mut self,
        function: Option<Node>,
        label: Option<(&'s str, Member)>,
    ) {
        self.self_function = function;
        self.self_label = label;
    }

    /// What the label names, from here to the end of the statement, as
    /// `name_definition`.
    pub(crate) fn name_label(&mut self, label: Option<(&'s str, Member)>) {
        self.self_label = label;
    }

    /// The part in work the block, `match` or loop at `node` ends. O(1).
    pub(crate) fn ends_at(&self, node: Node) -> Option<usize> {
        self.ends_at.get(&node).copied()
    }

    /// The part in work the block, `match` or loop at `node` ends from
    /// here, none for none; what it ended before. O(1).
    pub(crate) fn hand_ends(&mut self, node: Node, ends: Option<usize>) -> Option<usize> {
        match ends {
            Some(ends) => self.ends_at.replace(node, ends),
            None => self.ends_at.remove(&node),
        }
    }

    /// Each `_` of the signatures in work that is a binder with no name:
    /// its node, the level of its binder and its variable.
    pub(crate) fn signature_holes(&self) -> &[(Node, u32, luminus_rules::Local)] {
        &self.signature_holes
    }

    /// A `_` of the signature in work is a binder with no name.
    pub(crate) fn signature_hole(&mut self, hole: (Node, u32, luminus_rules::Local)) {
        self.signature_holes.push(hole);
    }

    /// The signature whose holes start at `holes` is written: they name
    /// nothing after.
    pub(crate) fn drop_signature_holes(&mut self, holes: usize) {
        self.signature_holes.truncate(holes);
    }

    /// What the statement in work does with its locals, read when first
    /// asked by `read`.
    pub(crate) fn uses(
        &mut self,
        read: impl FnOnce() -> luminus_names::blocks::Uses<'s>,
    ) -> &luminus_names::blocks::Uses<'s> {
        self.uses.get_or_insert_with(read)
    }

    /// Where each name is written in the statement in work, read when
    /// first asked by `read`.
    pub(crate) fn name_places(
        &mut self,
        read: impl FnOnce() -> crate::writes::NamePlaces<'s>,
    ) -> &mut crate::writes::NamePlaces<'s> {
        self.name_places.get_or_insert_with(read)
    }

    /// The walk stands in another statement: what was read of the one it
    /// stood in, and the parts its nodes ended, go.
    pub(crate) fn stand_in_another(&mut self) {
        self.uses = None;
        self.name_places = None;
        self.ends_at.clear();
    }

    /// The member whose body the statement in work gives.
    pub(crate) fn defining(&self) -> Option<Member> {
        self.defining
    }

    /// The statement in work gives the body of `member` from here.
    pub(crate) fn define(&mut self, member: Member) {
        self.defining = Some(member);
    }

    /// Sets aside where the binders of the result written next start,
    /// for a part walked elsewhere (`HoldsChecker::set_aside`).
    pub(crate) fn set_aside(&mut self) -> Option<usize> {
        self.result_parameters.take()
    }

    /// Brings back what `set_aside` set aside.
    pub(crate) fn bring_back(&mut self, result_parameters: Option<usize>) {
        self.result_parameters = result_parameters;
    }
}

/// Where the statement walk stood at a mark.
pub(crate) struct StatementWalkMark {
    result_parameters: Option<usize>,
    ends_at: luminus_structures::TrailMark,
    signature_holes: usize,
    body: Option<Node>,
    defining: Option<Member>,
    read_after: Option<(Node, luminus_rules::Expected)>,
}

/// What a walk sets for its own extent is put back by its setting on
/// every path, and what is read of the statement as written no attempt
/// changes: neither is marked.
impl luminus_structures::Part for StatementWalk<'_> {
    type Mark = StatementWalkMark;

    fn mark(&mut self) -> StatementWalkMark {
        let Self {
            result_parameters,
            ends_at,
            signature_holes,
            body,
            defining,
            read_after,
            self_function: _,
            main_body: _,
            self_label: _,
            self_closed: _,
            self_value_closed: _,
            uses: _,
            name_places: _,
            value_of_an_end: _,
            typed_after: _,
        } = self;
        StatementWalkMark {
            result_parameters: *result_parameters,
            ends_at: ends_at.mark(),
            signature_holes: signature_holes.len(),
            body: *body,
            defining: *defining,
            read_after: *read_after,
        }
    }

    fn keep(&mut self, mark: StatementWalkMark) {
        self.ends_at.keep(mark.ends_at);
    }

    fn back(&mut self, mark: StatementWalkMark) {
        self.ends_at.back(mark.ends_at);
        self.signature_holes.truncate(mark.signature_holes);
        self.body = mark.body;
        self.defining = mark.defining;
        self.result_parameters = mark.result_parameters;
        self.read_after = mark.read_after;
    }
}

/// A field of the statement in work set for the extent of a walk
/// (`luminus_structures`, `setting.rs`), and only so.
macro_rules! statement_setting {
    ($(#[$meta:meta])* $name:ident$(<$lifetime:lifetime>)?($value:ty), $field:ident) => {
        luminus_structures::field_setting!(
            $(#[$meta])*
            pub(crate) $name$(<$lifetime>)?($value) for ['s] Walking<'s>,
            |check| &mut check.statement_walk.$field
        );
    };
}

statement_setting!(
    /// Where the binders of the function type whose result is written
    /// next start in the scope.
    ResultParameters(Option<usize>),
    result_parameters
);
statement_setting!(
    /// The function `self` names the definition inside.
    SelfFunction(Option<Node>),
    self_function
);
statement_setting!(
    /// Where the body of `main` begins in the scope, while the block in
    /// work is that body: none in a block inside it.
    MainBody(Option<usize>),
    main_body
);
statement_setting!(
    /// The label of the function that names the definition.
    SelfLabel<'s>(Option<(&'s str, Member)>),
    self_label
);
statement_setting!(
    /// The binders `Self` is applied to first.
    SelfClosed(Option<Items>),
    self_closed
);
statement_setting!(
    /// The binders `self` and the label are applied to first.
    SelfValueClosed(Option<Items>),
    self_value_closed
);
statement_setting!(
    /// The body of the function in work.
    Body(Option<Node>),
    body
);
statement_setting!(
    /// The statement ended next is the value of an end of a path.
    ValueOfAnEnd(bool),
    value_of_an_end
);
statement_setting!(
    /// The part whose type is read after it, where it is bound.
    TypedAfter(Option<Node>),
    typed_after
);
luminus_structures::field_setting!(
    /// All the walk holds for the statement in work, new for a statement
    /// read apart (`statement_apart`).
    pub(crate) WholeStatementWalk<'s>(StatementWalk<'s>) for ['s] Walking<'s>,
    |check| &mut check.statement_walk
);

/// A walk in `statement`, a statement apart from the one in work, with
/// nothing of either in work (`luminus_structures`, `setting.rs`):
/// what the walk holds for the statement in work is new, as what the
/// state read of it is (`luminus_checker_state`, `checker.rs`,
/// `StatementApart`), and all of it is put back after.
pub(crate) fn statement_apart(
    statement: luminus_abstract_syntax::Statement<'_>,
) -> (
    WholeStatementWalk<'_>,
    luminus_checker_state::checker::StatementApart<'_>,
) {
    (
        WholeStatementWalk(StatementWalk::default()),
        luminus_checker_state::checker::StatementApart(statement),
    )
}

//! The root of the checker over one block: the checker (the rules'
//! check and the state's parts), what the askers, the search and the
//! search for tokens keep, and what the walk alone holds over the block,
//! side by side: the `match`es whose ends meet, the constructors of the
//! block and where they were written, the members the blocks bind by
//! name and what they close over, the shapes of the `type`s nothing
//! binds, what the walk holds for the statement in work, and the walks
//! that wait. It lends each crate below its view (`HoldsAsking`,
//! `HoldsSearching`, `HoldsTokens`).
//!
//! **An attempt.** The mark of the root names every part and each field
//! of the walk's own, with how it comes back (`Driver`): a table changed
//! in place by its trail, a list that only grows by its length, a value a
//! part sets by what it was. O(the parts and fields) to mark and O(what
//! changed) to take back.

use crate::definitions::local::{Closed, LocalMember};
use crate::meetings::meeting::Meetings;
use crate::walk::steps::Step;
use luminus_checker_asking::view::{Asking, AskingKept, HoldsAsking};
use luminus_checker_search::view::{HoldsSearching, SearchKept, Searching};
use luminus_checker_state::checker::{Checker, Parts, Written};
use luminus_checker_state::context::Context;
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_state::logs::Appended;
use luminus_checker_tokens::view::{HoldsTokens, Tokens, TokensKept};
use luminus_checker_tokens::waiting::Postponed;
use luminus_names::names::{At, NotChecked};
use luminus_reduced::Node;
use luminus_rules::terms::{Block, Member};
use luminus_structures::Part;
use luminus_structures::{Trail, TrailMark, TrailedMap};
use std::sync::Arc;

/// The checker at work over one block, which `check_block`
/// (`definition.rs`) makes, walks the block with and takes apart to
/// freeze the check once the walk is done.
pub(crate) struct Walking<'s> {
    pub(crate) checker: Checker<'s>,
    pub(crate) asking: AskingKept<'s>,
    pub(crate) searching: SearchKept,
    pub(crate) tokens: TokensKept<'s>,
    /// How many statements of a block whose value is walked were opened,
    /// the number of the next (`block.rs`).
    pub(crate) statements_made: u32,
    /// Where each constructor of the block was written.
    // tidy(table): no answer: where each constructor of the block was written
    pub(crate) fields: TrailedMap<Member, Written>,
    /// Each `type` that nothing binds and mentions no other member of the
    /// block, its former and then its constructors, with the block of its
    /// shape the rules admitted when it had its last constructor: it is
    /// set apart in that block when the block freezes (`local.rs`,
    /// `unbound_type`).
    pub(crate) shapes: Vec<(Vec<Member>, Arc<Block>)>,
    /// The locals the member being written closes over, which its first
    /// binders stand for, and the members the blocks bound by name
    /// (`local.rs`).
    pub(crate) closed: Vec<Closed<'s>>,
    pub(crate) local_members: Vec<LocalMember<'s>>,
    /// The `match`es whose ends meet, in work or decided (`meetings.rs`).
    // tidy(table): no answer: the meetings of the definition in work, each changed in place as its
    // ends are walked; an attempt given up takes back what it changed
    pub(crate) meetings: Meetings<'s>,
    /// The role whose expected type the walk reads, where it reads one
    /// (`expected_types.rs`, `fits_expected`): its names are roles.
    pub(crate) reading_role: Option<crate::definitions::expected_types::Reading>,
    /// What the walk appends over the block.
    pub(crate) logs: Logs,
    /// What the walk holds for the statement in work.
    pub(crate) statement_walk: StatementWalk<'s>,
    /// What undoes each change the walk made in place to its own tables
    /// while an attempt is open (`Change`).
    changes: Trail<Change>,
    /// The walks that wait, each at the index its step in the unknowns
    /// names (`Waits::Walk`), none once taken up.
    kept: Vec<Option<Postponed<Step<'s>>>>,
    /// The parts in work of the walk (`luminus_checker_state`, `context.rs`).
    pub(crate) frames: Context<'s, WalkFrame<'s>>,
}

luminus_checker_state::frames! { pub(crate) WalkFrame<'s>;
    0 Ends(crate::writes::Ends<'s>),
    1 Loop(crate::loops::in_work::InWork<'s>),
    2 Recursive(crate::loops::local_recursion::Recursive<'s>),
    3 Type(crate::definitions::local::TypeLabel<'s>),
    4 Body(crate::loops::local_recursion::FunctionBody),
}

luminus_checker_state::logs! {
    Logs, LogsMark;
    /// The definitions that failed and gave no type.
    not_checked: Appended<NotChecked>,
    /// The body of each definition the statement in work wrote as its
    /// own: the rules write them where the statement ends
    /// (`Check::statement_ends`), each as a rule took it (`Defined`).
    bodies: Appended<luminus_rules::Defined>,
    /// The body of each function the statement in work wrote as a member
    /// of its own inside its value (`local.rs`, `function`;
    /// `lifted.rs`, `lifted`) that has not ended yet: each ends at
    /// the end of the next statement of a block where it can
    /// (`members_owed.rs`, `members_end`), and the rest where the statement
    /// ends.
    members_owed: Appended<luminus_rules::MemberOwed>,
    /// The definitions of the statement in work that may be names the
    /// rules know: each is stated once its cycle of calls is closed
    /// (`roles.rs`, `state_role`).
    known_owed: Appended<(crate::definitions::roles::RoleOwed, Member)>,
    /// Each `type` of the block, with the statement and the place of its
    /// name: where what its class reads was not final, the rules ask it
    /// again where the block ends, and say there what it refuses.
    formers_owed: Appended<(Member, u32, At)>,
    /// The fields written of locals with no address (`records.rs`).
    written_fields: Appended<crate::places::records::Written>,
    /// The locals used whole after fields of theirs were written: their
    /// writes stand no more (`records.rs`). A log that only grows, as
    /// every log an attempt may be open over.
    used_whole: Appended<luminus_rules::Local>,
    /// The cells of the locals with an address in scope, by their
    /// address, which their name stands for (`cells.rs`).
    // tidy(table): no answer: the cell of each local with an address in scope
    cells: TrailedMap<luminus_rules::Local, crate::places::cells::Cell>,
}

/// What the walk leaves where it is done, which the end of the block
/// reads.
pub(crate) struct Walked {
    pub(crate) shapes: Vec<(Vec<Member>, Arc<Block>)>,
    pub(crate) logs: Logs,
    // tidy(table): no answer: where each constructor of the block was written, as the walk left it
    pub(crate) fields: TrailedMap<Member, Written>,
}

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
    pub(crate) ends_at: TrailedMap<Node, usize>,
    /// Each `_` of the signatures in work that is a binder with no name:
    /// its node, the level of its binder and its variable.
    pub(crate) signature_holes: Vec<(Node, u32, luminus_rules::Local)>,
    /// The function that is the value of a definition whose type is
    /// stated apart: `self` names the definition inside it, as it does
    /// in a function whose signature gives the type.
    self_function: Option<Node>,
    /// Where the body of `main` of a root module begins in the scope: a
    /// path that leaves it to there or below leaves `main`, and leaves
    /// what `main` may leave (`root_module.rs`, `left`).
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
    pub(crate) uses: Option<luminus_names::blocks::Uses<'s>>,
    /// The body of the function in work, while it is walked.
    body: Option<Node>,
    /// Where each name is written in the statement in work, by the place
    /// of its token, read when first asked (`writes.rs`, `read_after`).
    // tidy(table): an answer read again: where each name is written in the statement in work and
    // the parent of each node, read off the statement as written, which no step of the walk
    // changes; dropped when the walk stands in another statement (`walked_again.rs`, `in_statement`)
    pub(crate) name_places: Option<crate::writes::NamePlaces<'s>>,
    /// The member whose body the statement in work gives.
    pub(crate) defining: Option<Member>,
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
    /// Where the body of `main` begins in the scope.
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
luminus_structures::field_setting!(
    /// All the walk holds for the statement in work, new for a statement
    /// read apart (`statement_apart`).
    pub(crate) WholeStatementWalk<'s>(StatementWalk<'s>) for ['s] Walking<'s>,
    |check| &mut check.statement_walk
);

/// Runs `walk` with `frame` a part in work of the walk, popped once
/// `walk` answers, on every path (`luminus_checker_state`, `context.rs`,
/// `framed`): the frame as `walk` left it, and the answer. `walk` is given
/// the place of the frame.
pub(crate) fn framed<'s, K: luminus_checker_state::context::Framed<'s, WalkFrame<'s>>, R>(
    check: &mut Walking<'s>,
    frame: K,
    walk: impl FnOnce(&mut Walking<'s>, usize) -> R,
) -> Result<(K, R), luminus_rules::Wrong> {
    fn frames<'a, 's>(check: &'a mut Walking<'s>) -> &'a mut Context<'s, WalkFrame<'s>> {
        &mut check.frames
    }
    luminus_checker_state::context::framed(check, frames, frame, walk)
}

/// A walk in `statement`, a statement apart from the one in work, with
/// nothing of either in work (`luminus_structures`, `setting.rs`):
/// what the walk holds for the statement in work is new, as what the
/// state read of it is (`luminus_checker_state`, `checker.rs`,
/// `StatementApart`), and all of it is put back after.
pub(crate) fn statement_apart(
    statement: luminus_reduced::Statement<'_>,
) -> (
    WholeStatementWalk<'_>,
    luminus_checker_state::checker::StatementApart<'_>,
) {
    (
        WholeStatementWalk(StatementWalk::default()),
        luminus_checker_state::checker::StatementApart(statement),
    )
}

/// A change the walk made in place to one of its own tables, as what
/// undoes it.
enum Change {
    /// A local a member closes over was found at a level.
    ClosedLevel {
        index: usize,
        before: Option<luminus_rules::terms::BinderLevel>,
    },
}

/// Where the root stood as an attempt began, part by part and field by
/// field (`Driver::attempt_marks`).
pub(crate) struct Mark<'s> {
    checker: <Checker<'s> as luminus_rules::Driver<'s>>::Mark,
    asking: luminus_checker_asking::view::Mark,
    searching: luminus_checker_search::view::Mark,
    tokens: luminus_checker_tokens::view::Mark,
    result_parameters: Option<usize>,
    frames: luminus_checker_state::context::Mark,
    kept: usize,
    fields: TrailMark,
    shapes: usize,
    closed: usize,
    local_members: usize,
    meetings: TrailMark,
    reading_role: Option<crate::definitions::expected_types::Reading>,
    logs: LogsMark,
    ends_at: TrailMark,
    signature_holes: usize,
    body: Option<Node>,
    defining: Option<Member>,
    changes: TrailMark,
}

impl<'s> Walking<'s> {
    pub(crate) fn new(checker: Checker<'s>) -> Self {
        Self {
            checker,
            asking: AskingKept::new(),
            searching: SearchKept::new(),
            tokens: TokensKept::new(),
            statements_made: 0,
            fields: TrailedMap::default(),
            shapes: Vec::new(),
            closed: Vec::new(),
            local_members: Vec::new(),
            meetings: Meetings::default(),
            reading_role: None,
            logs: Logs::default(),
            statement_walk: StatementWalk::default(),
            changes: Trail::new(),
            kept: Vec::new(),
            frames: Context::default(),
        }
    }

    /// The checker and what the walk leaves, where it is done.
    pub(crate) fn into_parts(self) -> (Checker<'s>, Walked) {
        let Self {
            checker,
            shapes,
            logs,
            fields,
            ..
        } = self;
        (
            checker,
            Walked {
                shapes,
                logs,
                fields,
            },
        )
    }

    /// Keeps a walk that waits; its index. O(1).
    pub(super) fn keep_walk(&mut self, postponed: Postponed<Step<'s>>) -> u32 {
        self.kept.push(Some(postponed));
        (self.kept.len() - 1) as u32
    }

    /// The walk kept at an index, until it is taken up.
    pub(super) fn walk_kept(&self, index: u32) -> Option<&Postponed<Step<'s>>> {
        self.kept.get(index as usize).and_then(Option::as_ref)
    }

    /// Takes a walk kept, to take it up: a walk is taken up once, and an
    /// attempt given up does not give it back (`Unknowns::mark_answered`).
    pub(super) fn take_walk(&mut self, index: u32) -> Option<Postponed<Step<'s>>> {
        self.kept.get_mut(index as usize).and_then(Option::take)
    }

    /// A local a member closes over is found at `level` from here.
    pub(crate) fn closed_at(&mut self, index: usize, level: luminus_rules::terms::BinderLevel) {
        let before = self.closed[index].level.replace(level);
        self.changes
            .record(|| Change::ClosedLevel { index, before });
    }

    /// Starts a statement with nothing in scope and nothing waiting: each
    /// part makes anew what lives for one statement.
    pub(crate) fn start_statement(
        &mut self,
        statement: luminus_reduced::Statement<'s>,
        index: u32,
    ) {
        luminus_checker_state::checker::start(&mut self.checker, statement, index);
        self.asking.statement_starts();
        self.searching.statement_starts();
        self.tokens.statement_starts();
        self.statement_walk = StatementWalk::default();
        self.kept.clear();
        self.frames = Context::default();
    }
}

/// An attempt marks every part of the root and each field of the walk's
/// own, and ends them in the same order: the walk's, then each part from
/// the top down to the checker.
impl<'s> luminus_rules::Driver<'s> for Walking<'s> {
    type Mark = Mark<'s>;

    fn before_attempt(&mut self) {
        self.checker.before_attempt();
    }

    fn attempt_marks(&mut self) -> Mark<'s> {
        let Self {
            checker,
            asking,
            searching,
            tokens,
            // A numbering no answer reads as made by the attempt.
            statements_made: _,
            fields,
            shapes,
            closed,
            local_members,
            meetings,
            reading_role,
            logs,
            statement_walk,
            changes,
            kept,
            frames,
        } = self;
        let StatementWalk {
            result_parameters,
            ends_at,
            signature_holes,
            body,
            defining,
            // Set for the extent of a walk by `with`, which puts each back
            // on every path, or for the statement by `name_definition`.
            self_function: _,
            main_body: _,
            self_label: _,
            self_closed: _,
            self_value_closed: _,
            uses: _,
            name_places: _,
        } = statement_walk;
        Mark {
            checker: checker.attempt_marks(),
            asking: asking.mark(),
            searching: searching.mark(),
            tokens: tokens.mark(),
            result_parameters: *result_parameters,
            frames: frames.mark(),
            kept: kept.len(),
            fields: fields.mark(),
            shapes: shapes.len(),
            closed: closed.len(),
            local_members: local_members.len(),
            meetings: meetings.mark(),
            reading_role: *reading_role,
            logs: logs.mark(),
            ends_at: ends_at.mark(),
            signature_holes: signature_holes.len(),
            body: *body,
            defining: *defining,
            changes: changes.mark(),
        }
    }

    fn attempt_ends(&mut self) {
        self.checker.attempt_ends();
    }

    fn attempt_kept(&mut self, mark: Mark<'s>) {
        self.frames.keep(mark.frames);
        self.fields.keep(mark.fields);
        self.meetings.keep(mark.meetings);
        self.logs.keep(mark.logs);
        self.statement_walk.ends_at.keep(mark.ends_at);
        self.changes.commit(mark.changes);
        self.tokens.keep(mark.tokens);
        self.searching.keep(mark.searching);
        self.asking.keep(mark.asking);
        self.checker.attempt_kept(mark.checker);
    }

    fn attempt_given_up(&mut self, mark: Mark<'s>) {
        self.frames.back(mark.frames);
        self.fields.back(mark.fields);
        self.meetings.back(mark.meetings);
        self.logs.back(mark.logs);
        self.statement_walk.ends_at.back(mark.ends_at);
        let closed = &mut self.closed;
        self.changes.back(mark.changes, |change| match change {
            Change::ClosedLevel { index, before } => {
                if let Some(closed) = closed.get_mut(index) {
                    closed.level = before;
                }
            }
        });
        self.reading_role = mark.reading_role;
        self.kept.truncate(mark.kept);
        self.shapes.truncate(mark.shapes);
        self.closed.truncate(mark.closed);
        self.local_members.truncate(mark.local_members);
        self.statement_walk
            .signature_holes
            .truncate(mark.signature_holes);
        self.statement_walk.body = mark.body;
        self.statement_walk.defining = mark.defining;
        self.statement_walk.result_parameters = mark.result_parameters;
        self.tokens.back(mark.tokens);
        self.searching.back(mark.searching);
        self.asking.back(mark.asking);
        self.checker.attempt_given_up(mark.checker);
    }

    fn after_given_up(&mut self) {
        self.checker.after_given_up();
    }
}

/// The root lends the askers' view.
impl<'s> HoldsAsking<'s> for Walking<'s> {
    fn asking(&mut self) -> Asking<'_, 's> {
        Asking {
            checker: &mut self.checker,
            asking: &mut self.asking,
        }
    }
}

/// The root lends the search's view.
impl<'s> HoldsSearching<'s> for Walking<'s> {
    fn searching(&mut self) -> Searching<'_, 's> {
        Searching {
            checker: &mut self.checker,
            asking: &mut self.asking,
            searching: &mut self.searching,
        }
    }
}

/// The root lends the view of the search for tokens.
impl<'s> HoldsTokens<'s> for Walking<'s> {
    fn tokens(&mut self) -> Tokens<'_, 's> {
        Tokens {
            checker: &mut self.checker,
            asking: &mut self.asking,
            searching: &mut self.searching,
            tokens: &mut self.tokens,
        }
    }
}

/// The root lends the rules' stack of the check.
impl<'s> luminus_rules::Layer<'s> for Walking<'s> {
    fn steps(&mut self) -> luminus_rules::Steps<'_, 's> {
        luminus_rules::Layer::steps(&mut self.checker.rules)
    }

    fn walk_stack(&mut self) -> &mut luminus_structures::GrowingStack {
        luminus_rules::Layer::walk_stack(&mut self.checker.rules)
    }
}

/// The root lends the view of typing of the check.
impl<'s> luminus_rules::HoldsTyping<'s> for Walking<'s> {
    #[inline]
    fn typing(&mut self) -> luminus_rules::Typing<'_, 's> {
        self.checker.rules.typing()
    }
}

/// The parts in work of the walk, the search for tokens and the askers
/// are set aside where they are `Apart`, and always where the binders of
/// the result written next start, which no part walked elsewhere is.
impl<'s> HoldsChecker<'s> for Walking<'s> {
    fn checker(&mut self) -> &mut Checker<'s> {
        &mut self.checker
    }

    type Aside = (
        Option<Context<'s, WalkFrame<'s>>>,
        Option<usize>,
        luminus_checker_tokens::view::Aside<'s>,
        luminus_checker_asking::view::Aside<'s>,
    );

    fn set_aside(&mut self, parts: Parts) -> Self::Aside {
        (
            matches!(parts, Parts::Apart).then(|| std::mem::take(&mut self.frames)),
            self.statement_walk.result_parameters.take(),
            self.tokens.set_aside(parts),
            self.asking.set_aside(parts),
        )
    }

    fn bring_back(&mut self, (frames, result_parameters, tokens, asking): Self::Aside) {
        if let Some(frames) = frames {
            self.frames = frames;
        }
        self.statement_walk.result_parameters = result_parameters;
        self.tokens.bring_back(tokens);
        self.asking.bring_back(asking);
    }
}

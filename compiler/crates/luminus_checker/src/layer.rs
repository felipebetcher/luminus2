//! The layer of the walk over the source, the top of the checker: the
//! layer below it (`luminus_checker_state`, `layer.rs`) and what the walk alone holds over
//! the block: the `match`es whose ends meet, the constructors of the
//! block and where they were written, the members the blocks bind by
//! name and what they close over, the shapes of the `type`s nothing
//! binds, what lives for the statement in work, and the walks that
//! wait.
//!
//! **An attempt.** `mark_own` names each field and how it comes back: a
//! table changed in place by its trail, a list that only grows by its
//! length, a value a part sets by what it was. O(the fields) to mark and
//! O(what changed) to take back.

use std::sync::Arc;

use luminus_reduced::{Node, Statement};
use luminus_rules::terms::{Block, Member};
use luminus_structures::{Trail, TrailMark, TrailedMap};

use crate::local::{Closed, LocalMember};
use crate::meetings::Meetings;
use crate::steps::Step;
use luminus_checker_asking::layer::Asking;
use luminus_checker_search::layer::Searching;
use luminus_checker_state::checker::{Checker, Parts, Written};
use luminus_checker_state::context::Context;
use luminus_checker_state::logs::Appended;
use luminus_checker_tokens::layer::Tokens;
use luminus_checker_tokens::waiting::Postponed;
use luminus_names::names::{At, NotChecked};

/// The walk over the source at work over one block, which `check_block`
/// (`definition.rs`) makes, walks the block with and takes apart to
/// freeze the check once the walk is done.
pub(crate) struct Walking<'s> {
    /// The layer below, which the walk reaches by dereference, and by
    /// this field where a borrow of it stands beside one of the walk's.
    pub(crate) below: Tokens<'s>,
    /// The statements of the file, which a fix may write in front of
    /// (`tags.rs`, the tag of a type of the file).
    pub(crate) statements: &'s [Statement<'s>],
    /// How many statements of a block whose value is walked were opened,
    /// the number of the next (`statements.rs`).
    pub(crate) statements_made: u32,
    /// Where each constructor of the block was written.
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
    pub(crate) meetings: Meetings<'s>,
    /// The role whose expected type the walk reads, where it reads one
    /// (`expected_types.rs`, `fits_expected`): its names are roles.
    pub(crate) reading_role: Option<crate::expected_types::Reading>,
    /// What the walk appends over the block.
    pub(crate) logs: Logs,
    /// What lives for the statement in work.
    pub(crate) of_statement: OfStatement<'s>,
    /// What undoes each change the walk made in place to its own tables
    /// while an attempt is open (`Change`).
    changes: Trail<Change>,
    /// The walks that wait, each at the index its step in the unknowns
    /// names (`Waits::Walk`), none once taken up.
    kept: Vec<Option<Postponed<Step<'s>>>>,
    /// The parts in work of the walk (`luminus_checker_state`, `context.rs`).
    pub(crate) frames: Context<'s, WalkFrame<'s>>,
}

luminus_checker_state::layer!(Walking, below: Tokens, [Searching, Asking, Checker]);

luminus_checker_state::frames! { WalkFrame<'s>;
    0 Ends(crate::writes::Ends<'s>),
    1 Loop(crate::loops::InWork<'s>),
    2 Recursive(crate::loops::Recursive<'s>),
    3 Type(crate::local::TypeLabel<'s>),
    4 Body(crate::loops::FunctionBody),
}

luminus_checker_state::logs! {
    Logs, LogsMark;
    /// The definitions that failed and gave no type.
    not_checked: Appended<NotChecked>,
    /// The body of each definition the statement in work wrote, its own
    /// and each function it wrote as a member of its own (`expression.rs`,
    /// `lifted`): the rules write them where the statement ends
    /// (`Check::statement_ends`), each as a rule took it (`Defined`).
    bodies: Appended<luminus_rules::Defined>,
    /// The definitions of the statement in work that may be names the
    /// rules know: each is stated once its cycle of calls is closed
    /// (`definition.rs`, `state_role`).
    known_owed: Appended<((luminus_names::role_table::Role, Node), Member)>,
    /// Each `type` of the block, with the statement and the place of its
    /// name: where what its class reads was not final, the rules ask it
    /// again where the block ends, and say there what it refuses.
    formers_owed: Appended<(Member, u32, At)>,
    /// The fields written of locals with no address (`records.rs`).
    written_fields: Appended<crate::records::Written>,
    /// The cells of the locals with an address in scope, by their
    /// address, which their name stands for (`cells.rs`).
    cells: TrailedMap<luminus_rules::Local, crate::cells::Cell>,
}

/// What the walk leaves where it is done, which the end of the block
/// reads.
pub(crate) struct Walked {
    pub(crate) shapes: Vec<(Vec<Member>, Arc<Block>)>,
    pub(crate) logs: Logs,
    pub(crate) fields: TrailedMap<Member, Written>,
}

/// What lives for the statement in work, of the walk: `statement_starts_own` makes it
/// anew, so nothing of it outlives its statement.
#[derive(Default)]
pub(crate) struct OfStatement<'s> {
    /// Where the binders of the function type whose result is written
    /// next start in the scope: a bare name of that result names one, and
    /// the binders of that result take it (`signatures.rs`,
    /// `SourceBinders`).
    pub(crate) result_parameters: Option<usize>,
    /// The part in work each block, `match` or loop ends, by its node
    /// (`writes.rs`, `hand_on`).
    pub(crate) ends_at: TrailedMap<Node, usize>,
    /// Each `_` of the signatures in work that is a binder with no name:
    /// its node, the level of its binder and its variable.
    pub(crate) signature_holes: Vec<(Node, u32, luminus_rules::Local)>,
    /// The function that is the value of a definition whose type is
    /// stated apart: `self` names the definition inside it, as it does
    /// in a function whose signature gives the type.
    pub(crate) self_function: Option<Node>,
    /// Where the body of `main` of a root module begins in the scope: a
    /// path that leaves it to there or below leaves `main`, and leaves
    /// what `main` may leave (`root_module.rs`, `left`).
    pub(crate) main_body: Option<usize>,
    /// The label of the function that is the value of the definition in
    /// work, which names the definition anywhere in its body, inside a
    /// lambda or a function written there too (`language/syntax.md`,
    /// Recursion).
    pub(crate) self_label: Option<(&'s str, Member)>,
    /// The binders `Self` is applied to first, inside a `type` a block
    /// binds.
    pub(crate) self_closed: Option<Vec<luminus_checker_asking::function_drivers::Item>>,
    /// The binders `self` and the label are applied to first, inside a
    /// function a block binds that is a member of its own (`local.rs`).
    pub(crate) self_value_closed: Option<Vec<luminus_checker_asking::function_drivers::Item>>,
    /// What the statement in work does with its locals (`luminus_names`, `blocks.rs`,
    /// `uses`), read when first asked.
    pub(crate) uses: Option<luminus_names::blocks::Uses<'s>>,
    /// The body of the function in work, while it is walked.
    pub(crate) body: Option<Node>,
    /// Where each name is written in the statement in work, by the place
    /// of its token, read when first asked (`writes.rs`, `read_after`).
    pub(crate) name_places: Option<crate::writes::NamePlaces<'s>>,
    /// The member whose body the statement in work gives.
    pub(crate) defining: Option<Member>,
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

/// Where the walk stood as an attempt began, field by field
/// (`Walking::mark_own`).
pub(crate) struct Mark {
    result_parameters: Option<usize>,
    frames: luminus_checker_state::context::Mark,
    kept: usize,
    fields: TrailMark,
    shapes: usize,
    closed: usize,
    local_members: usize,
    meetings: TrailMark,
    reading_role: Option<crate::expected_types::Reading>,
    logs: LogsMark,
    ends_at: TrailMark,
    signature_holes: usize,
    body: Option<Node>,
    defining: Option<Member>,
    changes: TrailMark,
}

impl<'s> Walking<'s> {
    pub(crate) fn new(below: Tokens<'s>, statements: &'s [Statement<'s>]) -> Self {
        Self {
            below,
            statements,
            statements_made: 0,
            fields: TrailedMap::default(),
            shapes: Vec::new(),
            closed: Vec::new(),
            local_members: Vec::new(),
            meetings: Meetings::default(),
            reading_role: None,
            logs: Logs::default(),
            of_statement: OfStatement::default(),
            changes: Trail::new(),
            kept: Vec::new(),
            frames: Context::default(),
        }
    }

    /// The layer below and what the walk leaves, where it is done.
    pub(crate) fn into_parts(self) -> (Checker<'s>, Walked) {
        let Self {
            below,
            shapes,
            logs,
            fields,
            ..
        } = self;
        (
            luminus_checker_state::layer::CheckerLayer::into_checker(below),
            Walked {
                shapes,
                logs,
                fields,
            },
        )
    }

    /// Keeps a walk that waits; its index. O(1).
    pub(crate) fn keep_walk(&mut self, postponed: Postponed<Step<'s>>) -> u32 {
        self.kept.push(Some(postponed));
        (self.kept.len() - 1) as u32
    }

    /// The walk kept at an index, until it is taken up.
    pub(crate) fn walk_kept(&self, index: u32) -> Option<&Postponed<Step<'s>>> {
        self.kept.get(index as usize).and_then(Option::as_ref)
    }

    /// Takes a walk kept, to take it up: a walk is taken up once, and an
    /// attempt given up does not give it back (`Unknowns::settle`).
    pub(crate) fn take_walk(&mut self, index: u32) -> Option<Postponed<Step<'s>>> {
        self.kept.get_mut(index as usize).and_then(Option::take)
    }

    /// A local a member closes over is found at `level` from here.
    pub(crate) fn closed_at(&mut self, index: usize, level: luminus_rules::terms::BinderLevel) {
        let before = self.closed[index].level.replace(level);
        self.changes
            .record(|| Change::ClosedLevel { index, before });
    }
}

impl<'s> luminus_checker_state::layer::OwnFields<'s> for Walking<'s> {
    type OwnMark = Mark;
    type OwnAside = (Option<Context<'s, WalkFrame<'s>>>, Option<usize>);

    /// Marks every field of the walk as an attempt begins, each named
    /// with how it comes back. O(the fields).
    fn mark_own(&mut self) -> Self::OwnMark {
        let Self {
            below: _,
            // Unchanged inside an attempt, or a numbering no answer reads
            // as made by the attempt.
            statements: _,
            statements_made: _,
            fields,
            shapes,
            closed,
            local_members,
            meetings,
            reading_role,
            logs,
            of_statement,
            changes,
            kept,
            frames,
        } = self;
        let OfStatement {
            result_parameters,
            ends_at,
            signature_holes,
            body,
            defining,
            // Set where the statement starts, bracketed on every path
            // (`local.rs`), or read once of the source.
            self_function: _,
            // Set where the body of `main` begins and taken back where it
            // ends, on every path (`statements.rs`, `block_in`).
            main_body: _,
            self_label: _,
            self_closed: _,
            self_value_closed: _,
            uses: _,
            name_places: _,
        } = of_statement;
        Mark {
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

    fn keep_own(&mut self, mark: Self::OwnMark) {
        self.frames.keep(mark.frames);
        self.fields.commit();
        self.meetings.commit();
        self.logs.keep(mark.logs);
        self.of_statement.ends_at.commit();
        self.changes.commit();
    }

    fn back_own(&mut self, mark: Self::OwnMark) {
        self.frames.back(mark.frames);
        self.fields.back(mark.fields);
        self.meetings.back(mark.meetings);
        self.logs.truncate(mark.logs);
        self.of_statement.ends_at.back(mark.ends_at);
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
        self.of_statement
            .signature_holes
            .truncate(mark.signature_holes);
        self.of_statement.body = mark.body;
        self.of_statement.defining = mark.defining;
        self.of_statement.result_parameters = mark.result_parameters;
    }

    /// The parts in work where they are `Apart`, and always where the
    /// binders of the result written next start, which no part walked
    /// elsewhere is.
    fn set_aside_own(
        &mut self,
        parts: Parts,
    ) -> (Option<Context<'s, WalkFrame<'s>>>, Option<usize>) {
        (
            matches!(parts, Parts::Apart).then(|| std::mem::take(&mut self.frames)),
            self.of_statement.result_parameters.take(),
        )
    }

    fn bring_back_own(
        &mut self,
        (frames, result_parameters): (Option<Context<'s, WalkFrame<'s>>>, Option<usize>),
    ) {
        if let Some(frames) = frames {
            self.frames = frames;
        }
        self.of_statement.result_parameters = result_parameters;
    }

    /// Starts a statement with nothing in scope and nothing waiting
    /// (`CheckerLayer::start_statement`): what lives for the one before is
    /// gone.
    fn statement_starts_own(&mut self) {
        self.of_statement = OfStatement::default();
        self.kept.clear();
        self.frames = Context::default();
    }
}

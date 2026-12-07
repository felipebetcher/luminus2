//! The root of the checker over one block: the checker (the rules'
//! check and the state's parts), what the askers, the search and the
//! search for tokens keep, and the walk's own parts, side by side, each
//! in the module of its concept: the statements opened (`binding.rs`),
//! where the constructors were written (`types.rs`), the `type`s nothing
//! binds and the members the blocks bind by name (`local.rs`), the
//! `match`es whose ends meet (`meeting.rs`), the role whose expected type
//! is read (`expected_types.rs`), the fields written (`records.rs`), the
//! cells (`cells.rs`), what the statement and the block owe their ends
//! (`members_owed.rs`, `block.rs`), what the walk holds for the statement
//! in work (`statement.rs`), the walks that wait (`steps.rs`) and the
//! parts in work (`frames`). Each part's fields are private to its
//! module, which writes them by its methods. The root lends each crate
//! below its view (`HoldsAsking`, `HoldsSearching`, `HoldsTokens`), and a
//! function of the walk the parts it reads.
//!
//! **An attempt.** Each part marks its own fields (`Part`), and the mark
//! of the root names every part (`Driver`). O(the parts) to mark and
//! O(what changed) to take back.

use crate::blocks::binding::StatementsOpened;
use crate::definitions::block::BlockOwed;
use crate::definitions::expected_types::RoleRead;
use crate::definitions::local::{LocalMembers, ShapesApart};
use crate::definitions::types::ConstructorsWritten;
use crate::meetings::meeting::Meetings;
use crate::places::cells::Cells;
use crate::places::records::FieldsWritten;
use crate::statement_end::members_owed::StatementOwed;
use crate::walk::statement::StatementWalk;
use crate::walk::steps::WalksKept;
use luminus_checker_goals::view::{HoldsSearching, SearchKept, Searching};
use luminus_checker_state::checker::{Checker, Parts};
use luminus_checker_state::context::Context;
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_tokens::view::{HoldsTokens, Tokens, TokensKept};
use luminus_checker_unification::view::{Asking, AskingKept, HoldsAsking};
use luminus_rules::terms::{Block, Member};
use luminus_structures::Part;
use std::sync::Arc;

/// The checker at work over one block, which `check_block`
/// (`definition.rs`) makes, walks the block with and takes apart to
/// freeze the check once the walk is done. Its fields are the parts,
/// visible to the crate so that a function is lent the parts it reads
/// side by side.
pub(crate) struct Walking<'s> {
    pub(crate) checker: Checker<'s>,
    pub(crate) asking: AskingKept<'s>,
    pub(crate) searching: SearchKept,
    pub(crate) tokens: TokensKept<'s>,
    pub(crate) statements_opened: StatementsOpened,
    pub(crate) constructors_written: ConstructorsWritten,
    pub(crate) shapes: ShapesApart,
    pub(crate) local_members: LocalMembers<'s>,
    // tidy(table): no answer: the meetings of the definition in work, each changed in place as its
    // ends are walked; an attempt given up takes back what it changed
    pub(crate) meetings: Meetings<'s>,
    pub(crate) role_read: RoleRead,
    pub(crate) fields_written: FieldsWritten,
    pub(crate) cells: Cells,
    pub(crate) statement_owed: StatementOwed,
    pub(crate) block_owed: BlockOwed,
    pub(crate) statement_walk: StatementWalk<'s>,
    pub(crate) kept: WalksKept<'s>,
    pub(crate) frames: Context<'s, WalkFrame<'s>>,
}

luminus_checker_state::frames! { pub(crate) WalkFrame<'s>;
    0 Ends(crate::writes::Ends<'s>),
    1 Loop(crate::loops::in_work::InWork<'s>),
    2 Recursive(crate::loops::local_recursion::Recursive<'s>),
    3 Type(crate::definitions::local::TypeLabel<'s>),
    4 Body(crate::loops::local_recursion::FunctionBody),
}

/// What the walk leaves where it is done, which the end of the block
/// reads.
pub(crate) struct Walked {
    pub(crate) shapes: Vec<(Vec<Member>, Arc<Block>)>,
    pub(crate) block_owed: BlockOwed,
    pub(crate) constructors_written: ConstructorsWritten,
}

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

/// Where the root stood as an attempt began, part by part
/// (`Driver::attempt_marks`).
pub(crate) struct Mark<'s> {
    checker: <Checker<'s> as luminus_rules::Driver<'s>>::Mark,
    asking: luminus_checker_unification::view::Mark,
    searching: luminus_checker_goals::view::Mark,
    tokens: luminus_checker_tokens::view::Mark,
    constructors_written: <ConstructorsWritten as Part>::Mark,
    shapes: <ShapesApart as Part>::Mark,
    local_members: <LocalMembers<'s> as Part>::Mark,
    meetings: luminus_structures::TrailMark,
    role_read: <RoleRead as Part>::Mark,
    fields_written: <FieldsWritten as Part>::Mark,
    cells: <Cells as Part>::Mark,
    statement_owed: <StatementOwed as Part>::Mark,
    block_owed: <BlockOwed as Part>::Mark,
    statement_walk: <StatementWalk<'s> as Part>::Mark,
    kept: <WalksKept<'s> as Part>::Mark,
    frames: luminus_checker_state::context::Mark,
}

impl<'s> Walking<'s> {
    pub(crate) fn new(checker: Checker<'s>) -> Self {
        Self {
            checker,
            asking: AskingKept::new(),
            searching: luminus_checker_search::driver::search_kept(),
            tokens: TokensKept::new(),
            statements_opened: StatementsOpened::default(),
            constructors_written: ConstructorsWritten::default(),
            shapes: ShapesApart::default(),
            local_members: LocalMembers::default(),
            meetings: Meetings::default(),
            role_read: RoleRead::default(),
            fields_written: FieldsWritten::default(),
            cells: Cells::default(),
            statement_owed: StatementOwed::default(),
            block_owed: BlockOwed::default(),
            statement_walk: StatementWalk::default(),
            kept: WalksKept::default(),
            frames: Context::default(),
        }
    }

    /// The checker and what the walk leaves, where it is done.
    pub(crate) fn into_parts(self) -> (Checker<'s>, Walked) {
        let Self {
            checker,
            shapes,
            block_owed,
            constructors_written,
            ..
        } = self;
        (
            checker,
            Walked {
                shapes: shapes.into_list(),
                block_owed,
                constructors_written,
            },
        )
    }

    /// Starts a statement with nothing in scope and nothing waiting: each
    /// part makes anew what lives for one statement.
    pub(crate) fn start_statement(
        &mut self,
        statement: luminus_abstract_syntax::Statement<'s>,
        index: u32,
    ) {
        luminus_checker_state::checker::start(&mut self.checker, statement, index);
        self.asking.statement_starts();
        self.searching.statement_starts();
        self.tokens.statement_starts();
        self.statement_walk = StatementWalk::default();
        self.kept = WalksKept::default();
        self.frames = Context::default();
    }
}

/// An attempt marks every part of the root, and ends them in the same
/// order: the walk's own, then each part from the top down to the
/// checker.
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
            statements_opened: _,
            constructors_written,
            shapes,
            local_members,
            meetings,
            role_read,
            fields_written,
            cells,
            statement_owed,
            block_owed,
            statement_walk,
            kept,
            frames,
        } = self;
        Mark {
            checker: checker.attempt_marks(),
            asking: asking.mark(),
            searching: searching.mark(),
            tokens: tokens.mark(),
            constructors_written: constructors_written.mark(),
            shapes: shapes.mark(),
            local_members: local_members.mark(),
            meetings: meetings.mark(),
            role_read: role_read.mark(),
            fields_written: fields_written.mark(),
            cells: cells.mark(),
            statement_owed: statement_owed.mark(),
            block_owed: block_owed.mark(),
            statement_walk: statement_walk.mark(),
            kept: kept.mark(),
            frames: frames.mark(),
        }
    }

    fn attempt_ends(&mut self) {
        self.checker.attempt_ends();
    }

    fn attempt_kept(&mut self, mark: Mark<'s>) {
        self.frames.keep(mark.frames);
        self.constructors_written.keep(mark.constructors_written);
        self.shapes.keep(mark.shapes);
        self.local_members.keep(mark.local_members);
        self.meetings.keep(mark.meetings);
        self.role_read.keep(mark.role_read);
        self.fields_written.keep(mark.fields_written);
        self.cells.keep(mark.cells);
        self.statement_owed.keep(mark.statement_owed);
        self.block_owed.keep(mark.block_owed);
        self.statement_walk.keep(mark.statement_walk);
        self.kept.keep(mark.kept);
        self.tokens.keep(mark.tokens);
        self.searching.keep(mark.searching);
        self.asking.keep(mark.asking);
        self.checker.attempt_kept(mark.checker);
    }

    fn attempt_given_up(&mut self, mark: Mark<'s>) {
        self.frames.back(mark.frames);
        self.constructors_written.back(mark.constructors_written);
        self.shapes.back(mark.shapes);
        self.local_members.back(mark.local_members);
        self.meetings.back(mark.meetings);
        self.role_read.back(mark.role_read);
        self.fields_written.back(mark.fields_written);
        self.cells.back(mark.cells);
        self.statement_owed.back(mark.statement_owed);
        self.block_owed.back(mark.block_owed);
        self.statement_walk.back(mark.statement_walk);
        self.kept.back(mark.kept);
        self.tokens.back(mark.tokens);
        self.searching.back(mark.searching);
        self.asking.back(mark.asking);
        self.checker.attempt_given_up(mark.checker);
    }

    fn after_given_up(&mut self) {
        self.checker.after_given_up();
    }
}

/// Lends the view of `Asking`, `Searching` or `Tokens` over the parts of
/// a root, field by field, so that a part of the walk's own is lent beside
/// it to the same call: `f(&mut lend!(check, Asking), &mut check.meetings)`.
/// The view `HoldsAsking` lends is the same, through one borrow of the
/// whole root.
macro_rules! lend {
    ($check:expr, Asking) => {
        luminus_checker_unification::view::Asking {
            checker: &mut $check.checker,
            asking: &mut $check.asking,
        }
    };
    ($check:expr, Searching) => {
        luminus_checker_goals::view::Searching {
            checker: &mut $check.checker,
            asking: &mut $check.asking,
            searching: &mut $check.searching,
        }
    };
    ($check:expr, Tokens) => {
        luminus_checker_tokens::view::Tokens {
            checker: &mut $check.checker,
            asking: &mut $check.asking,
            searching: &mut $check.searching,
            tokens: &mut $check.tokens,
        }
    };
}
pub(crate) use lend;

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
        luminus_checker_unification::view::Aside<'s>,
    );

    fn set_aside(&mut self, parts: Parts) -> Self::Aside {
        (
            matches!(parts, Parts::Apart).then(|| std::mem::take(&mut self.frames)),
            self.statement_walk.set_aside(),
            self.tokens.set_aside(parts),
            self.asking.set_aside(parts),
        )
    }

    fn bring_back(&mut self, (frames, result_parameters, tokens, asking): Self::Aside) {
        if let Some(frames) = frames {
            self.frames = frames;
        }
        self.statement_walk.bring_back(result_parameters);
        self.tokens.bring_back(tokens);
        self.asking.bring_back(asking);
    }
}

//! The members a rule asks of the library by a row: data the driver
//! gives before a rule runs and does not change while one does, as the
//! rules in force are. The checker's check and the rules' admission
//! of a block are given the rows of the scope of the block alike
//! (`Admissions::admit`).
//!
//! A row is what a rule asks for: a member the block in work may state
//! it read beside its terms (`Block::rules`) in a role `Stating` of the
//! member it names (`Known::stating`), the instance of a judgment or of
//! `View` at a former among them; or the `Content` and the `List` a
//! rule writes the type of the cells of an array with. Each module keeps
//! the members of its blocks by the row each answers (`StatedRows`).
//! A check is given the rows of the file of the block in work, those of
//! the module of each block of another file that has any, by the address
//! of the block, and those of the modules of roles below the file. A
//! row that names a member is read in the file, in the module of the
//! member named and in the modules of roles: an instance is declared in
//! the module of its trait, which plays a role, or of its former, and a
//! member that plays a role in a module of roles. Nothing is merged for
//! a file that reaches many modules.
//!
//! What it gives is trusted for which member answers a row, as the scope
//! of a block is, and for nothing else: the check writes or reads the
//! mention and checks the member is stated what the row asks
//! (`Check::stated_mention`, `Check::library_applied`). That none does
//! is believed only of a row no role of the run answers: the rows the
//! roles the run declares answer alone, which whoever orders the run
//! reads of the syntax of every module of roles before any file is
//! checked, are given beside, and one of them no member answers is
//! refused (`NoRule`), never read as none: its member is declared after
//! the block in its module, or failed, or was not given. Each row asked
//! is told to the driver, once between two times it takes them, in the
//! order asked (`Check::take_rows_asked`): what the block in work read
//! of the modules of roles, and a row none answers, which may rest on a
//! declaration that failed, are the driver's to say.
//!
//! Time: a row is O(1) expected in each table, and the tables read are
//! the file's, one by block, the modules of roles below, and the rows
//! the roles of the run answer alone. Space: a module holds each of its
//! rows once, and the run each row a role answers alone; a check holds
//! four references.

use std::sync::Arc;

use luminus_structures::{Map, PersistentMap, Set};
use luminus_terms::{Block, Member, Stating};

use crate::rules_in_force::Symbol;
use crate::run::Wrong;

/// A row: what a rule asks a member of the library by.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum StatedRow {
    /// The member stated `stating` of the member named, none where the
    /// role names no member (`Known::stating`).
    Stating(Stating, Option<Symbol>),
    /// The member stated a known name that names no other member, as
    /// `Known::Content`, `Known::List` and the types of `main`.
    Alone(luminus_terms::Known),
}

impl StatedRow {
    /// The row that names `named`, the member of a block of another file.
    #[must_use]
    pub fn stating(stating: Stating, named: Option<(&Arc<Block>, Member)>) -> Self {
        Self::Stating(
            stating,
            named.map(|(block, member)| Symbol::of(block, member)),
        )
    }
}

/// The members of one module by the row each answers.
pub type StatedRows = Map<StatedRow, (Arc<Block>, Member)>;

/// The rows of the module of each block of another file that has any,
/// by the address of the block.
pub type RowsByBlock = PersistentMap<usize, Arc<StatedRows>>;

/// The rows a check may read, which it is made with
/// (`InForceForBlock`); none answers a row of a check made with none.
#[derive(Clone, Copy, Default)]
pub struct RowsInForce<'s> {
    // tidy(table): no answer: the rows of the file
    own: Option<&'s StatedRows>,
    // tidy(table): no answer: the rows of the module of each block of another file
    by_block: Option<&'s RowsByBlock>,
    // tidy(table): no answer: the rows of each module of roles below
    below: &'s [Arc<StatedRows>],
    /// The rows a role the run declares answers alone.
    // tidy(table): no answer: the rows the roles the run declares answer alone
    declared: Option<&'s Set<StatedRow>>,
}

impl<'s> RowsInForce<'s> {
    /// The rows of the file, of the module of each block of another
    /// file, and of the modules of roles below the file, and the rows the
    /// roles the run declares answer alone.
    #[must_use]
    pub fn new(
        own: &'s StatedRows,
        by_block: &'s RowsByBlock,
        below: &'s [Arc<StatedRows>],
        declared: &'s Set<StatedRow>,
    ) -> Self {
        Self {
            own: Some(own),
            by_block: Some(by_block),
            below,
            declared: Some(declared),
        }
    }

    /// The member that answers a row, where one does; none where none
    /// does and no role the run declares answers it. O(1) expected in
    /// each table read.
    ///
    /// # Errors
    ///
    /// `Unanswered` where a role the run declares answers the row and no
    /// member given does.
    pub fn member(self, row: StatedRow) -> Result<Option<(&'s Arc<Block>, Member)>, Unanswered> {
        let found = |rows: &'s StatedRows| rows.get(&row).map(|(block, member)| (block, *member));
        if let Some(found) = self.own.and_then(found) {
            return Ok(Some(found));
        }
        if let (StatedRow::Stating(_, Some(named)), Some(by_block)) = (row, self.by_block)
            && let Some(found) = by_block.get(&named.block()).and_then(|rows| found(rows))
        {
            return Ok(Some(found));
        }
        if let Some(found) = self.below.iter().find_map(|rows| found(rows)) {
            return Ok(Some(found));
        }
        match self
            .declared
            .is_some_and(|declared| declared.contains(&row))
        {
            true => Err(Unanswered),
            false => Ok(None),
        }
    }
}

/// A row a role the run declares answers that no member given answers
/// (`RowsInForce::member`): a rule refuses where it asks it
/// (`Wrong::Unanswered`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Unanswered;

impl From<Unanswered> for Wrong {
    fn from(Unanswered: Unanswered) -> Self {
        Self::Unanswered
    }
}

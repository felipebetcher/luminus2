//! The places the text names where what a step reads must be known
//! where it stands (`language/syntax.md`, Unification, Where paths meet;
//! `language/tokens.md`, A request that waits), and what becomes there of
//! what a press leaves open (`Boundary::left_open`). The press itself is
//! `stages.rs`, `pressed`.
//!
//! Time: O(1), and O(the heads) to read whether an unknown is a part of a
//! head begun since a meeting.

use luminus_checker_asking::view::Asking;
use luminus_checker_state::checker::Stopping;
use luminus_checker_state::waited::Juncture;
use luminus_rules::terms::Unknown;

/// A place the text names where what a step reads must be known where it
/// stands, so what it waits on is forced: the comparisons that wait on it
/// asked at last and its defaults given, as where its statement ends.
/// Only these places make one, each by its maker, and forcing takes one
/// (`press`, `pressed`), so a step that has none of them cannot force: it
/// waits (`luminus_checker_state`, `Stop`). Who makes each is listed in
/// `luminus_tidy`, `forces_wait`.
///
/// Where paths meet, a part of a loop's head opened since the meeting
/// began is no unknown left open: the entry, each call and each exit of
/// the loop are one meeting, decided once the body is walked
/// (`language/values.md`, `loop`, The carried type), so a step on the
/// path that waits on such a part waits on it, passed up, and is read
/// once the head is decided (`heads_since`).
#[derive(Clone, Copy)]
pub struct Boundary {
    juncture: Juncture,
    heads_since: Option<usize>,
}

impl Boundary {
    /// The end of a statement: a read bound in front, a statement of its
    /// own (`language/syntax.md`, Blocks), and a binding by a pattern,
    /// whose block reads what it takes apart where it stands.
    pub fn statement_ends() -> Self {
        Self {
            juncture: Juncture::StatementEnds,
            heads_since: None,
        }
    }

    /// The end of a definition, where nothing more will be solved
    /// (`language/syntax.md`, Unification): the measure of a definition
    /// that calls itself, decided once its cycle is walked.
    pub fn definition_ends() -> Self {
        Self {
            juncture: Juncture::DefinitionEnds,
            heads_since: None,
        }
    }

    /// Where paths meet, what each path leaves is read there
    /// (`language/syntax.md`, Where paths meet; `language/tokens.md`, A
    /// request that waits): an end of a `match`, the entry, a call and an
    /// exit of a loop, an exit of the body of `main`, and the measure of a
    /// loop, read over its calls.
    pub fn paths_meet() -> Self {
        Self {
            juncture: Juncture::PathsMeet,
            heads_since: None,
        }
    }

    /// What a statement decides for the rest of its block
    /// (`stages.rs`, `decided_for_the_block`).
    pub(crate) fn for_the_block() -> Self {
        Self {
            juncture: Juncture::ForTheBlock,
            heads_since: None,
        }
    }

    /// A later request reads what an earlier one that waits takes
    /// (`language/tokens.md`, A request that waits): it presses that one,
    /// and waits for it only where that fixes nothing. The search for
    /// tokens alone reads a claim, so only this crate makes it.
    pub(crate) fn claim_read() -> Self {
        Self {
            juncture: Juncture::ClaimRead,
            heads_since: None,
        }
    }

    /// The same place, where the heads of loops from the `since`-th on
    /// began since the paths that meet here began: a part of one of them
    /// that waits is waited on, not said open.
    pub fn heads_since(self, since: usize) -> Self {
        Self {
            heads_since: Some(since),
            ..self
        }
    }

    /// What becomes of what is still open once pressed, `open`: a part of
    /// a head that began since the paths that meet here did is waited on.
    /// Where other paths meet, or a statement decides for the rest of its
    /// block, a part of a head that waits is kept
    /// (`heads::kept_where_pressed`): what is read there is read where it
    /// stands, and the decision comes after. Anything else is said where
    /// it was left out, LUS2002, at a place that must know it, as where
    /// the definition ends; elsewhere the step waits on it.
    pub(crate) fn left_open(self, check: &mut Asking<'_, '_>, open: Unknown) -> Stopping<Left> {
        if self.heads_since.is_some_and(|since| {
            luminus_checker_asking::heads::part_of_a_head_since(check.asking, open, since)
        }) {
            return Ok(Left::PassedUp);
        }
        let keeps = matches!(self.juncture, Juncture::PathsMeet | Juncture::ForTheBlock);
        if keeps && luminus_checker_asking::heads::kept_where_pressed(check, open)? {
            return Ok(Left::Kept);
        }
        Ok(match self.says_what_is_open() {
            true => Left::Said,
            false => Left::PassedUp,
        })
    }

    /// Whether what is still open once pressed is said where it was left
    /// out, LUS2002, as where the definition ends; elsewhere the step
    /// waits on it.
    fn says_what_is_open(self) -> bool {
        matches!(
            self.juncture,
            Juncture::DefinitionEnds | Juncture::PathsMeet | Juncture::ForTheBlock
        )
    }
}

/// What becomes of an unknown a press left open (`Boundary::left_open`).
pub(crate) enum Left {
    /// The step waits on it, passed up.
    PassedUp,
    /// It was a part of a loop's head, kept: the step is asked again.
    Kept,
    /// LUS2002 for it.
    Said,
}

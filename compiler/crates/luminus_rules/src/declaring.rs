//! What whoever proposes a block states through the check: a name, an
//! import, a member reserved, a declaration, whether a definition is an
//! action, how a cycle ends, a budget, a name the rules know; and the
//! freeze of the block in work once every entry is given. What the
//! attributes of an `external` write the driver hands as written, and
//! the rules read it against the declared type (`external_stated`).
//!
//! Time: O(1) for each statement but the freeze, which costs the block,
//! and what an `external`'s attributes write, O(the binders of its type
//! and the names written). Space: what is stated, once.

use crate::ConversionReads;
use crate::value::Environment;
use luminus_rules_block_in_work::builder::Fresh;
use luminus_rules_block_in_work::builder::NotFrozen;
use luminus_rules_block_in_work::builder::Writer;
use luminus_rules_block_in_work::layer::HoldsWork;
use luminus_rules_block_in_work::run::Refusal;
use luminus_rules_block_in_work::run::Wrong;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::RefiningForRules;
use luminus_rules_typing::layer::HoldsTyping;
use luminus_rules_typing::rules_only::OpenEntriesForRules;
use luminus_rules_typing::rules_only::TypedPartsForRules;
use luminus_rules_typing::typed::Typed;
use luminus_rules_use_count::layer::{HoldsCountKept, ReadsCountKept};
use luminus_rules_use_count::rules_only::LogReadsForRules;
use luminus_terms::Block;
use luminus_terms::Depth;
use luminus_terms::Known;
use luminus_terms::Member;
use luminus_terms::Name;
use luminus_terms::Read;
use luminus_terms::Target;
use luminus_terms::Unknown;
use std::sync::Arc;

impl<'s> crate::admission::check::Check<'s> {
    /// The writer of the block in work, read: what it declares and
    /// states, and where it stands. Whoever runs the rules writes
    /// through them alone.
    pub fn writer(&self) -> &Writer<'s> {
        &self.writer
    }

    /// A name of the block in work, which the terms its rules write
    /// read: no statement of the theory.
    pub fn name(&mut self, text: &str) -> Name {
        self.work_mut().name(text)
    }

    /// A new member of the block in work, with no declaration: no
    /// statement until a rule declares it, and the block freezes only
    /// with each member declared.
    pub fn reserve_member(&mut self) -> Member {
        self.work_mut().reserve()
    }

    /// A mention of a member of another block, through the table of
    /// imports of the block in work: whether that block stood is held
    /// where the block is admitted (`Admissions`).
    pub fn import(&mut self, block: &'s Arc<Block>, member: Member) -> Target {
        self.work_mut().import(block, member)
    }

    /// Starts a statement of the block: the binders a statement that
    /// failed left open are given up, and the writer stands at the top,
    /// with no refinement in force. Inside a bracket, where a rule is in
    /// work, it gives up nothing, and the check stands in a bracket from
    /// then on, so it ends no statement and is admitted nowhere
    /// (`bracket_open`). O(the refinements in force).
    pub fn statement_starts(&mut self) {
        if self.count_kept().bracket_open() {
            self.count_kept_mut().mark_replaced();
            return;
        }
        // What a statement that failed left open is given up with it.
        self.count_kept_mut().forget_begun();
        drop(self.work_mut().detach(Depth::OUTERMOST));
        self.work_mut().stand_in(Fresh::NEW, Environment::EMPTY);
        self.converting().refine_to(None);
    }

    /// Declares a member reserved ahead of its body, of a type a rule
    /// typed.
    ///
    /// # Errors
    ///
    /// `Malformed` where the member is declared already, or the part is
    /// no type.
    pub fn declare(&mut self, member: Member, type_: &Typed) -> Result<(), Refusal> {
        self.is_type_of_member(member, type_)?;
        self.typing().write_declared(member, type_);
        Ok(())
    }

    /// Declares a member with no body, of a type a rule typed, held as a
    /// mark says (`Declaration::External`), with what its attributes
    /// state of it as the rules read them against its type
    /// (`external_stated`): that is trusted, as `extern` is the trust
    /// boundary, but where each is read, which the rules check there.
    ///
    /// # Errors
    ///
    /// `Malformed` where the member is declared already, or the part is
    /// no type.
    pub fn declare_external(
        &mut self,
        member: Member,
        type_: &Typed,
        mark: Option<luminus_terms::Class>,
        variadic: Option<u32>,
        stated: ExternalStated,
    ) -> luminus_rules_block_in_work::run::Rule<()> {
        self.is_type_of_member(member, type_)?;
        let ExternalStated {
            polarities,
            depth,
            on_values,
        } = stated;
        self.typing().write_external(
            member,
            type_,
            mark,
            variadic,
            (polarities, depth, on_values),
        );
        Ok(())
    }

    /// What the attributes of an `external` wrote of it, as they wrote it,
    /// read against its declared type (`language/syntax.md`,
    /// Attributes): each binder `polarity` names is a binder of the
    /// former of a sort, named once and among the first
    /// `Polarities::BINDERS`; the binder `depth` names is one of the
    /// former, of a `Natural` or of the bound of a mask (`depth_binder`);
    /// and an operation on values is a function that runs and takes and
    /// gives no value used once (`operation_on_values_fits`). The answer
    /// is what the declaration states, which only this makes, or which
    /// attribute does not fit. O(the binders of the type and the names
    /// written).
    ///
    /// # Errors
    ///
    /// The bound of the check, and a wait on an unknown.
    pub fn external_stated(
        &mut self,
        type_: crate::value::Value,
        written: &ExternalWritten<'_>,
    ) -> luminus_rules_block_in_work::run::Rule<Result<ExternalStated, WrittenRefused>> {
        if written.on_values && !self.operation_on_values_fits(type_)? {
            return Ok(Err(WrittenRefused::OnValues));
        }
        let binders = self.typing().former_binders(type_)?;
        let position = |name: &str, of_sort: bool| {
            binders
                .iter()
                .position(|(binder, sort)| (*sort || !of_sort) && binder.as_deref() == Some(name))
        };
        let depth = match written.depth {
            None => None,
            Some(name) => {
                let Some(position) = position(name, false).and_then(|at| u8::try_from(at).ok())
                else {
                    return Ok(Err(WrittenRefused::Depth));
                };
                match self.converting().depth_binder(type_, &[], position) {
                    Ok(_) => Some(position),
                    Err(Refusal::Wrong(Wrong::Bound(budget))) => {
                        return Err(Wrong::Bound(budget).into());
                    }
                    Err(Refusal::Stuck(unknown)) => return Err(Refusal::Stuck(unknown)),
                    Err(_) => return Ok(Err(WrittenRefused::Depth)),
                }
            }
        };
        let mut polarities = luminus_terms::Polarities::MIXED;
        let mut named: Vec<usize> = Vec::new();
        for &(name, polarity) in written.polarities {
            let found = position(name, true)
                .filter(|at| !named.contains(at))
                .and_then(|at| {
                    named.push(at);
                    polarities.with(u32::try_from(at).ok()?, polarity)
                });
            match found {
                Some(with) => polarities = with,
                None => return Ok(Err(WrittenRefused::Polarity)),
            }
        }
        Ok(Ok(ExternalStated {
            polarities,
            depth,
            on_values: written.on_values,
        }))
    }

    /// Whether a declared type is that of a machine operation on values
    /// (`#[operation_on_values]`, `language/syntax.md`, Attributes): a
    /// function that runs and takes and gives no value used once (rule 6
    /// of Rules), so no token and no access. The rules' own: asked of what
    /// the attribute writes (`external_stated`), so no driver states an
    /// operation on values by its type. O(the binders).
    ///
    /// # Errors
    ///
    /// The bound of the check, and a wait on an unknown.
    fn operation_on_values_fits(
        &mut self,
        type_: crate::value::Value,
    ) -> luminus_rules_block_in_work::run::Rule<bool> {
        if self
            .converting()
            .settled_head(type_)?
            .function_type()
            .is_none()
        {
            return Ok(false);
        }
        let telescope = self.converting().telescope(type_)?;
        if self.converting().telescope_kind(&telescope)? != luminus_terms::Kind::Runs {
            return Ok(false);
        }
        Ok(!self.converting().takes_or_gives_used_once(type_)?)
    }

    /// Whether a part can be the type of a member declared now: the
    /// member has no declaration, and the part is of a sort. O(1).
    fn is_type_of_member(&mut self, member: Member, type_: &Typed) -> Result<(), Refusal> {
        if self.writer.declaration(member).is_some() {
            return Err(Wrong::malformed().into());
        }
        self.work.alive(type_.attempt()).map_err(Refusal::from)?;
        // A type made under a refinement is a type there alone.
        if !self.in_force(type_.refined()) {
            return Err(Wrong::Misplaced.into());
        }
        match self.converting().settled_head(type_.type_())?.sort_parts() {
            Some(_) => Ok(()),
            None => Err(Wrong::malformed().into()),
        }
    }

    /// A member a statement that failed left (`Writer::fail`): it stays
    /// with its type, or of a closed type, and the block is not admitted.
    /// What it is left as: a declared type that still reaches an unknown
    /// its value was to fill is none, and what mentions it is not checked.
    pub fn failed(&mut self, member: Member) -> luminus_rules_block_in_work::builder::FailedMember {
        self.work_mut().fail(member, false)
    }

    /// States whether a definition is an action, as the driver found it
    /// from the reasons the rules logged: held, where the block ends,
    /// against those reasons (`ends.rs`, `stated_action`).
    pub fn state_acts(&mut self, member: Member, acts: luminus_terms::Acts) {
        self.work_mut().set_acts(member, acts);
    }

    /// States that a cycle of calls is whole and how each of its
    /// definitions ends, as the driver found it: from here on each
    /// unfolds. Held, where the block ends, against the mentions and the
    /// places the rules logged (`ends.rs`, `stated_termination`,
    /// `stated_holds`). What was found while its definitions did not
    /// unfold may be found otherwise now: the rules stand at another
    /// position (`position_moved`).
    pub fn close_cycle(&mut self, cycle: &[luminus_terms::Ending<'_>]) {
        self.work_mut().close_cycle(cycle);
        self.position_moved();
    }

    /// States the `n` of `budget(n)` a member is checked within: a
    /// limit, which only refuses.
    pub fn state_budget(&mut self, member: Member, budget: std::num::NonZeroU64) {
        self.work_mut().state_budget(member, budget);
    }

    /// States that a definition unfolds only where its arguments are
    /// closed (`#[unfolds_only_when_closed]`): it unfolds in fewer places,
    /// and conversion decides less, never otherwise.
    pub fn state_only_when_closed(&mut self, member: Member) {
        self.work_mut().state_only_when_closed(member);
    }

    /// States that a former declares a log at a binder
    /// (`TermBuilder::state_log`), which whoever searches for a proof
    /// reads: no statement a rule reads.
    pub fn state_log(&mut self, former: Member, log: luminus_terms::Log) {
        self.work_mut().state_log(former, log);
    }

    /// States that a member is a name the rules know, or none, and holds
    /// it at once (`stated_known`): one refused is stated none.
    ///
    /// # Errors
    ///
    /// What `stated_known` refuses.
    pub fn state_known(
        &mut self,
        member: Member,
        known: Option<Known>,
    ) -> Result<(), luminus_rules_block_in_work::run::Refusal> {
        self.work_mut().state_known(member, known);
        let held = self.stated_known(member);
        if held.is_err() {
            self.work_mut().state_known(member, None);
        }
        held
    }

    /// Gives up every entry still open, for a block that failed: nothing
    /// will give one a value, and no term the block keeps holds one, so
    /// the block freezes (`freeze`). O(the unknowns of the block).
    pub(crate) fn give_up_open(&mut self) {
        let open: Vec<Unknown> = self
            .writer
            .builder
            .unsolved()
            .filter(|&unknown| {
                matches!(
                    self.entries.row(unknown),
                    luminus_rules_block_in_work::entries::Entry::Of { .. }
                )
            })
            .collect();
        for unknown in open {
            self.entries_mut().give_up(unknown);
        }
    }

    /// Ends the check and freezes the block in work, with groups of
    /// members set apart in blocks of their own
    /// (`TermBuilder::freeze_apart`): the value of each entry is written
    /// where the entry stood. `apart` holds each group that may be set
    /// apart with the block that is it, shared already; the answer says
    /// which were, by their place there, in the order set apart. Gives
    /// back the region, for the next check. This is the one way the
    /// writer leaves a check.
    ///
    /// # Errors
    ///
    /// `NotFrozen::Open` where an entry is still open, which a block that
    /// stands may not leave and a block that failed gives up first
    /// (`give_up_open`), and what the builder refuses.
    pub(crate) fn freeze(
        self,
        apart: &[(Vec<Member>, Arc<Block>)],
    ) -> (
        Result<(luminus_terms::Apart, Vec<usize>), NotFrozen>,
        crate::value::Region,
    ) {
        let open = self.entries.open;
        let (writer, region) = self.finish();
        let groups: Vec<Vec<Member>> = apart.iter().map(|(group, _)| group.clone()).collect();
        let mut set_apart = Vec::new();
        let frozen = match open {
            0 => writer
                .builder
                .freeze_apart(&groups, |group, _, _| {
                    let at = apart
                        .iter()
                        .position(|(members, _)| members.as_slice() == group)
                        .expect("a group set apart is one of those given");
                    set_apart.push(at);
                    Arc::clone(&apart[at].1)
                })
                .map_err(NotFrozen::Refused),
            _ => Err(NotFrozen::Open),
        };
        (frozen.map(|frozen| (frozen, set_apart)), region)
    }

    /// Makes the row of an unknown of a block written by hand, which the
    /// builder made before the check: an open entry of `type_`, a value
    /// of the scope of no binder. Every unknown the check's writer makes
    /// has its row from its maker (`unknown_here`, `unknown_beside`, the
    /// raise). O(1).
    ///
    /// # Errors
    ///
    /// `Malformed` where the unknown has a row already or was made under
    /// a binder.
    pub fn declare_entry(
        &mut self,
        unknown: Unknown,
        type_: crate::value::Value,
    ) -> Result<(), luminus_rules_block_in_work::run::Wrong> {
        let made = self.entries.row(unknown);
        if !matches!(made, luminus_rules_block_in_work::entries::Entry::GivenUp)
            || self.writer.builder.unknown_depth(unknown) != Depth::OUTERMOST
            || unknown.index() < self.entries.made()
        {
            return Err(luminus_rules_block_in_work::run::Wrong::malformed());
        }
        self.working()
            .entry_made(unknown, type_, (Environment::EMPTY, None))
    }
}

/// What the attributes of an `external` wrote, as they wrote it: each
/// binder `#[polarity(...)]` names with the polarity it writes, the
/// binder `#[depth(...)]` names, and whether `#[operation_on_values]`
/// stands before it (`Check::external_stated`).
pub struct ExternalWritten<'a> {
    pub polarities: &'a [(&'a str, luminus_terms::Polarity)],
    pub depth: Option<&'a str>,
    pub on_values: bool,
}

/// What the declaration of an `external` states of it, as the rules read
/// what its attributes wrote against its type (`Check::external_stated`),
/// which alone makes one.
#[must_use]
pub struct ExternalStated {
    polarities: luminus_terms::Polarities,
    depth: Option<u8>,
    on_values: bool,
}

/// The attribute of an `external` its declared type does not fit.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum WrittenRefused {
    Polarity,
    Depth,
    OnValues,
}

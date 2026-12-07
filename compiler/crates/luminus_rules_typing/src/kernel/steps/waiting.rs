//! A step of a rule that waits on a comparison conversion left blocked:
//! what it holds (`Waiting`, `Fitted`), the next step it answers (`Next`),
//! and how the rule goes on once the driver answers (`GoesOn`, sealed so
//! only a rule of this crate goes on).
//!
//! Time: O(the pairs blocked) to answer a step. Space: the pairs and the
//! rule held.

use crate::kernel::layer::Typing;
use luminus_rules_block_in_work::run::Refusal;
use luminus_rules_block_in_work::run::Wrong;
use luminus_rules_conversion::layer::ConversionReads;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::QuestionsForRules;
use luminus_rules_conversion::rules_only::UndecidedForRules;
use luminus_rules_conversion::undecided::Blocked;
use luminus_rules_conversion::undecided::Comparison;
use luminus_rules_conversion::undecided::Conversion;
use luminus_rules_conversion::undecided::Undecided;

/// A rule that is a value, stopped at a comparison of a type found with
/// a type expected that conversion left blocked (`call.rs`, the top).
/// The step that compared has done nothing it must undo: what it was
/// given is held here, not taken. Its driver reads the pairs and the two
/// types and solves what it can; the rules then ask the pairs again and
/// the rule goes on from that step, the comparison owed where they are
/// still blocked (`owed.rs`). `S` is where the rule stopped, which only
/// the rule reads.
#[must_use]
pub struct Waiting<S> {
    rule: S,
    blocked: Blocked,
    comparison: Comparison,
}

impl<S> Waiting<S> {
    pub(crate) fn new(rule: S, blocked: Blocked, comparison: Comparison) -> Self {
        Self {
            rule,
            blocked,
            comparison,
        }
    }

    /// What conversion could not decide.
    pub fn blocked(&self) -> Blocked {
        self.blocked
    }

    /// The rule goes on, once its driver solved what it could from the
    /// pairs: the rules ask the pairs again. Where they are equal the
    /// rule goes on; where one is apart the rule is refused; where some
    /// are still blocked the comparison is owed (`owed.rs`) and the rule
    /// goes on, its driver given the handle to ask it again.
    ///
    /// # Errors
    ///
    /// `Mismatch` or `Level` where the two are apart, `Misplaced` where
    /// the refinement it was asked under is not in force or its attempt
    /// was given up, and what the next step refuses.
    pub fn answered<'s>(
        self,
        check: &mut Typing<'_, 's>,
    ) -> Result<(S::Step, Option<crate::kernel::steps::owed::Owed>), Refusal>
    where
        S: GoesOn,
    {
        check.converting().answered_where_asked(&self.comparison)?;
        let levels = check.conversion.levels_mark();
        match check.pairs_again(self.blocked)? {
            Conversion::Equal => Ok((self.rule.go_on(check)?, None)),
            Conversion::Blocked(left) => {
                let waits_on = check.first_waits_on(left);
                let owed = check.owe(self.comparison, waits_on);
                Ok((self.rule.go_on(check)?, Some(owed)))
            }
            apart @ Conversion::Apart(_) => {
                let refused = check.conversion.levels_refused_since(levels);
                let refusal = match check
                    .converting()
                    .fitted_after(self.comparison, apart, refused)
                {
                    Err(refusal) => refusal,
                    Ok(()) => Wrong::malformed().into(),
                };
                Ok((self.rule.refused(check, refusal)?, None))
            }
        }
    }

    /// The answer of a driver with no unknown, the driver of a finished
    /// term: what conversion left blocked stays blocked, and the rule
    /// refuses on the unknown it waits on, or answers that refusal its
    /// own way (`GoesOn::refused`).
    ///
    /// # Errors
    ///
    /// `Misplaced` where it was made in an attempt given up, or the
    /// refinement it was asked under is not in force; what the rule
    /// makes of the refusal.
    pub(crate) fn stays_blocked<'s>(self, check: &mut Typing<'_, 's>) -> Result<S::Step, Refusal>
    where
        S: GoesOn,
    {
        check.converting().answered_where_asked(&self.comparison)?;
        let refusal = check.converting().refusal_of(self.blocked);
        self.rule.refused(check, refusal)
    }

    /// The rule goes on past the comparison, which the rules owe and tell
    /// whoever runs them to ask again (`Check::take_owed`): for the driver
    /// of a finished term reading a term written back, whose parts the
    /// rules that made the values compared already.
    ///
    /// # Errors
    ///
    /// `Misplaced` where it was made in an attempt given up, or the
    /// refinement it was asked under is not in force; what the next
    /// step refuses.
    pub(crate) fn handed_back<'s>(self, check: &mut Typing<'_, 's>) -> Result<S::Step, Refusal>
    where
        S: GoesOn,
    {
        check.converting().answered_where_asked(&self.comparison)?;
        check.owe_told(self.comparison, None, None);
        self.rule.go_on(check)
    }
}

/// What a question of the rules answers where it compares a value with
/// a type on the way, as the proposer's application of values does: its
/// answer, and each comparison conversion left blocked, which its asker
/// goes on from as a driver goes on from a step that waits. The answer
/// comes only from `Fitted::answered`, where the rules ask the pairs
/// again and owe what is still blocked, or from `Fitted::settled`, where
/// what is still blocked refuses; so no asker takes a blocked comparison
/// for one that holds.
#[must_use]
pub struct Fitted<T> {
    answer: T,
    waiting: Vec<(Blocked, Comparison)>,
    /// For each comparison, the row it is owed as already, where what
    /// the question did stands before it is answered (`fill_unknown`), or
    /// it is a row asked again (`Check::owed_asked`).
    owed: Vec<Option<u32>>,
    /// Whether the values compared are values given to binders: a
    /// mismatch is then `Unfitted`.
    of_values: bool,
}

impl<T> Fitted<T> {
    pub fn new(answer: T, waiting: Vec<(Blocked, Comparison)>, of_values: bool) -> Self {
        let owed = vec![None; waiting.len()];
        Self {
            answer,
            waiting,
            owed,
            of_values,
        }
    }

    /// A question whose answer stands already, as an unknown given a
    /// value: each comparison it left blocked is owed at once, so one
    /// whose asker drops the answer stays owed. O(the comparisons).
    pub fn owed_now<'s>(
        check: &mut Typing<'_, 's>,
        answer: T,
        waiting: Vec<(Blocked, Comparison)>,
    ) -> Self {
        let owed = waiting
            .iter()
            .map(|&(blocked, comparison)| {
                let waits_on = check.first_waits_on(blocked);
                Some(check.owe(comparison, waits_on).index())
            })
            .collect();
        Self {
            answer,
            waiting,
            owed,
            of_values: false,
        }
    }

    /// A row asked again, whole (`Check::owed_asked`): the pairs it left
    /// blocked answer for that row.
    pub(super) fn of_row(answer: T, waiting: Option<(Blocked, Comparison)>, row: u32) -> Self {
        let owed = waiting.iter().map(|_| Some(row)).collect();
        Self {
            answer,
            waiting: waiting.into_iter().collect(),
            owed,
            of_values: false,
        }
    }

    /// Each comparison conversion left blocked, in the order it was asked.
    #[must_use]
    pub fn waiting(&self) -> &[(Blocked, Comparison)] {
        &self.waiting
    }

    /// The answer, once its asker solved what it could from the pairs:
    /// the rules ask the pairs of each comparison again, in their order,
    /// a pair apart refused from the one place a fit is
    /// (`Check::fitted_after`), and each comparison still blocked owed
    /// (`owed.rs`), its handle given in its place for the asker to ask it
    /// again; none for each found equal, whose row is discharged.
    ///
    /// # Errors
    ///
    /// `Mismatch`, or `Unfitted` for values given to binders, `Level`, and
    /// `Misplaced` where the refinement a comparison was asked under is
    /// not in force or its attempt was given up.
    pub fn answered<'s>(
        self,
        check: &mut Typing<'_, 's>,
    ) -> Result<(T, Vec<Option<crate::kernel::steps::owed::Owed>>), Refusal> {
        let of_values = self.of_values;
        let mut owed = Vec::with_capacity(self.waiting.len());
        for ((blocked, comparison), row) in self.waiting.into_iter().zip(self.owed) {
            check.converting().answered_where_asked(&comparison)?;
            let levels = check.conversion.levels_mark();
            match check.pairs_again(blocked)? {
                Conversion::Equal => {
                    if let Some(row) = row {
                        check.kept.owing_mut().discharge(row);
                    }
                    owed.push(None);
                }
                Conversion::Blocked(left) => {
                    let waits_on = check.first_waits_on(left);
                    let handle =
                        match row.and_then(|row| check.kept.owing().owed_handle(row, waits_on)) {
                            Some(handle) => handle,
                            None => check.owe(comparison, waits_on),
                        };
                    owed.push(Some(handle));
                }
                apart @ Conversion::Apart(_) => {
                    let refused = check.conversion.levels_refused_since(levels);
                    return Err(Self::refused(check, comparison, apart, of_values, refused));
                }
            }
        }
        Ok((self.answer, owed))
    }

    /// The answer, where every comparison is found equal once its asker
    /// solved what it could from the pairs: one still blocked refuses on
    /// what it waits on, and is owed only where it was already.
    ///
    /// # Errors
    ///
    /// As `answered`, and the unknown a comparison still blocked waits on.
    pub fn settled<'s>(self, check: &mut Typing<'_, 's>) -> Result<T, Refusal> {
        let of_values = self.of_values;
        for ((blocked, comparison), row) in self.waiting.into_iter().zip(self.owed) {
            check.converting().answered_where_asked(&comparison)?;
            let levels = check.conversion.levels_mark();
            match check.pairs_again(blocked)? {
                Conversion::Equal => {
                    if let Some(row) = row {
                        check.kept.owing_mut().discharge(row);
                    }
                }
                Conversion::Blocked(left) => return Err(check.converting().refusal_of(left)),
                apart @ Conversion::Apart(_) => {
                    let refused = check.conversion.levels_refused_since(levels);
                    return Err(Self::refused(check, comparison, apart, of_values, refused));
                }
            }
        }
        Ok(self.answer)
    }

    /// The refusal of a comparison apart, `Unfitted` for values given to
    /// binders.
    fn refused(
        check: &mut Typing<'_, '_>,
        comparison: Comparison,
        apart: Conversion,
        of_values: bool,
        levels_refused: bool,
    ) -> Refusal {
        match check
            .converting()
            .fitted_after(comparison, apart, levels_refused)
        {
            Err(refusal) if of_values && refusal.is_mismatch() => refusal.unfitted(),
            Err(refusal) => refusal,
            Ok(()) => Wrong::malformed().into(),
        }
    }
}

/// What a step answers where the one part it asks is compared with a
/// type: the step after it, or that the comparison waits, with the rule
/// stopped at `S`.
#[must_use]
pub enum Next<S: GoesOn> {
    Step(S::Step),
    /// Boxed, since it is rare and the step after is moved at each step.
    Waits(Box<Waiting<S>>),
}

/// Where a rule that is a value stopped at a comparison, and how it goes
/// on once its driver answered. Sealed: each rule that is a value has
/// one, in its module.
pub trait GoesOn: sealed::Sealed {
    /// What the rule answers to its next step.
    type Step;

    /// Goes on from the step that compared, as if the two types were
    /// one.
    ///
    /// # Errors
    ///
    /// What the next step refuses.
    fn go_on<'s>(self, check: &mut Typing<'_, 's>) -> Result<Self::Step, Refusal>;

    /// What the rule answers where the comparison is refused once the
    /// driver answered: the refusal, as where conversion refuses at
    /// once. A rule that answers a refused comparison otherwise, or ends
    /// what it holds open first, says so here.
    ///
    /// # Errors
    ///
    /// The refusal, or what the rule makes of it.
    fn refused<'s>(
        self,
        check: &mut Typing<'_, 's>,
        refusal: Refusal,
    ) -> Result<Self::Step, Refusal>
    where
        Self: Sized,
    {
        let _ = check;
        Err(refusal)
    }
}

/// What a part asked at a type comes to, for a rule that is a value
/// (`Check::has_type_or_waits`): it has the type, or the comparison is
/// blocked and the rule hands it to its driver.
pub enum Compared {
    Holds,
    Waits(Blocked, Comparison),
}

pub(crate) mod sealed {
    pub trait Sealed {}
}

impl<'s> Typing<'_, 's> {
    /// A pair asked again as it was asked first, once what it waited on
    /// is solved: by conversion alone.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn asked_again(&mut self, pair: &Undecided) -> Result<Conversion, Wrong> {
        Self::as_asked(self, pair, |check| {
            if pair.fit {
                check.converting().conversion_fit(pair.left, pair.right)
            } else {
                check.converting().conversion(pair.left, pair.right)
            }
        })
    }

    /// The pairs of a blocked answer asked again by conversion alone, in
    /// the order conversion met them, once whoever goes on from them
    /// solved what it could, the unknown a pair waits on or another it
    /// meets. Equal where every pair is, apart where one is, and blocked
    /// on those left otherwise. O(the pairs, and the conversion of each).
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    fn pairs_again(&mut self, blocked: Blocked) -> Result<Conversion, Wrong> {
        let mut answer = Conversion::Equal;
        for pair in self.converting().blocked_pairs(blocked) {
            let again = self.asked_again(&pair)?;
            answer = self.converting().and(answer, again);
            if matches!(answer, Conversion::Apart(_)) {
                return Ok(answer);
            }
        }
        Ok(answer)
    }
}

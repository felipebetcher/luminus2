//! The brackets: the one way the rules run code of whoever drives them.
//! Each is one function, given the driver and its code, that opens the
//! bracket, runs the code with the driver, and closes it with what the
//! code answered, on every path (`log.rs`, `Driver`): a part walked in a
//! record of its own, a question aside, a statement in front, a walk
//! taken up where it stood, the body of a definition, a member written
//! inside another, and the scope of an entry.
//!
//! Time: O(1) to open and to close a bracket, beside what the code costs.
//! Space: one mark for each bracket open.

use crate::kernel::layer::HoldsTyping;
use crate::kernel::layer::Typing;
use crate::kernel::termination::bodies::AwaitedBody;
use crate::kernel::termination::bodies::AwaitedSignature;
use crate::kernel::termination::bodies::Body;
use crate::kernel::typed::Typed;
use crate::kernel::typed::TypedPartsForRules;
use crate::value::Environment;
use crate::value::Value;
use luminus_rules_block_in_work::builder::Fresh;
use luminus_rules_block_in_work::entries::Verdict;
use luminus_rules_block_in_work::run::Wrong;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::RefiningForRules;
use luminus_rules_conversion::undecided::Comparison;
use luminus_rules_conversion::undecided::Undecided;
use luminus_rules_use_count::layer::{HoldsCountKept, HoldsCounting, ReadsCountKept};
use luminus_rules_use_count::log::Apart;
use luminus_rules_use_count::log::Computes;
use luminus_rules_use_count::log::DefinitionBegun;
use luminus_rules_use_count::log::Opened;
use luminus_rules_use_count::log::Raised;
use luminus_rules_use_count::log::StatementDepth;
use luminus_rules_use_count::log::Subject;
use luminus_rules_use_count::log::SubjectKind;
use luminus_rules_use_count::log::WalkGave;
use luminus_rules_use_count::rules_only::LogForRules;
use luminus_rules_use_count::rules_only::LogReadsForRules;
use luminus_rules_use_count::rules_only::SubjectForRules;
use luminus_terms::Depth;
use luminus_terms::Member;
use luminus_terms::Unknown;

impl<'s> Typing<'_, 's> {
    /// Stands where an entry was made, the driver's `inside`: the writer
    /// in the entry's scope, under the binders open there and no other,
    /// and the refinement it was made under in force; then everything as
    /// it was, on every path. So work kept with an entry, a walk that
    /// waited on it or a stage that fills it, is taken up where the
    /// entry stands, and a driver puts no other scope and no other
    /// refinement in force. O(the refinements between the two, both
    /// ways) beside `inside`.
    ///
    /// # Errors
    ///
    /// `Given::NotOpen` where it is no entry of a type, and nothing is
    /// run.
    pub fn in_scope_of<D: Driver<'s>, T>(
        driver: &mut D,
        unknown: Unknown,
        inside: impl FnOnce(&mut D) -> T,
    ) -> Result<T, luminus_rules_block_in_work::run::Wrong> {
        let check = driver.typing();
        let (Some(environment), Some(refined)) = (
            check.entries.environment(unknown),
            check.entries.refinement(unknown),
        ) else {
            return Err(luminus_rules_block_in_work::run::Wrong::Given(
                luminus_rules_block_in_work::run::Given::NotOpen,
            ));
        };
        Ok(Self::standing_in(
            driver,
            (Some(unknown), environment, refined),
            inside,
        ))
    }

    /// Stands at the top of the block, the driver's `inside`: no binder
    /// open, no local in scope and no refinement in force, as a member
    /// written there; then everything as it was, on every path. O(the
    /// refinements in force, both ways) beside `inside`.
    pub fn at_top<D: Driver<'s>, T>(driver: &mut D, inside: impl FnOnce(&mut D) -> T) -> T {
        Self::standing_in(driver, (None, Environment::EMPTY, None), inside)
    }

    fn standing_in<D: Driver<'s>, T>(
        driver: &mut D,
        (unknown, environment, refined): (
            Option<Unknown>,
            Environment,
            Option<crate::value::Refinement>,
        ),
        inside: impl FnOnce(&mut D) -> T,
    ) -> T {
        let mut check = driver.typing();
        let from = (
            check.writer.environment_now(),
            check.converting().refinement(),
        );
        // The scope of the entry, or the top of the block.
        let detached = match unknown {
            Some(unknown) => check.writer.detach_into(unknown),
            None => check.writer.detach(Depth::OUTERMOST),
        };
        check.writer.stand_in(Fresh::NEW, environment);
        check.converting().refine_to(refined);
        let opened = check.counting().bracket_opens();
        let answer = inside(driver);
        let mut check = driver.typing();
        check.counting().bracket_closes(opened);
        // The binders open around are brought back whatever an attempt
        // inside took back, as the writer stood before.
        check.writer.attach(detached);
        check.writer.stand_in(Fresh::NEW, from.0);
        check.converting().refine_to(from.1);
        answer
    }
}

impl<'s> Typing<'_, 's> {
    /// The value of a definition, walked: it stands in the position
    /// entered for it, its events there where it was walked apart, and
    /// the checker computes it where the definition is of class `free`
    /// (`language/syntax.md`, Definitions). What it holds that may not
    /// end is the definition's to state (`holds.rs`).
    ///
    /// # Errors
    ///
    /// `Misplaced`.
    pub(crate) fn definition_ends(
        &mut self,
        begun: DefinitionBegun,
        value: &Typed,
    ) -> Result<(), Wrong> {
        let DefinitionBegun {
            entry,
            mark,
            around,
            type_,
        } = begun;
        self.count_kept_mut().definition_value_ends(around);
        let taken = self.take_place(value);
        if taken.is_ok()
            && let Ok(computed) = self.value(value)
        {
            // A cell of static memory: the checker computes the content it
            // starts with (`language/values.md`, `memory.static`). The
            // value is read for it only where a mention of the static
            // cell stood at it.
            let stood = self.count_kept().static_at_value_since(entry.event());
            self.counting().definition_computed(computed, stood);
            let cell = match stood {
                true => self.converting().static_called(computed).ok().flatten(),
                false => None,
            };
            match cell {
                Some((held, content)) => self.count_kept_mut().content_ends(entry, content, held),
                None => self.count_kept_mut().constant_ends(entry, computed, type_),
            }
        }
        self.count_kept_mut().leave();
        self.count_kept_mut().nothing_runs_since(mark);
        taken
    }

    /// Walks the value of a definition at the top level, the driver's
    /// `walk`, where a function may have keys (`language/values.md`,
    /// What is chosen at compile time). O(1) beside `walk`.
    pub fn definition_walk<D: Driver<'s>, T>(driver: &mut D, walk: impl FnOnce(&mut D) -> T) -> T {
        let mut check = driver.typing();
        let around = check.count_kept_mut().definition_value_begins();
        let opened = check.counting().bracket_opens();
        let answer = walk(driver);
        let mut check = driver.typing();
        if check.counting().bracket_closes(opened) {
            check.count_kept_mut().definition_value_ends(around);
        }
        answer
    }

    /// Walks the value of a definition at the top level whose type is
    /// found from it, the driver's `walk`, as `definition_walk` does, and
    /// takes it as `subject` (`defined`), where `typed` says it stands in
    /// what `walk` answers: it stands where the checker computes it, as
    /// the value of a definition whose type is written does. `type_` is
    /// its type, an unknown the driver made, which `walk` solves once
    /// it knows it: whether a function written inside the value is code
    /// waits for it (`language/values.md`, What runs). It is none where
    /// the value is a function written with its signature, which gives
    /// the type inside the walk: its body is code. O(1) beside `walk`.
    ///
    /// # Errors
    ///
    /// What `walk` refuses, and what `defined` does.
    pub fn found_definition<D: Driver<'s>, T, E: From<Wrong>>(
        driver: &mut D,
        (subject, type_): (&Subject, Option<Value>),
        walk: impl FnOnce(&mut D) -> Result<T, E>,
        typed: fn(&T) -> &Typed,
    ) -> Result<T, E> {
        let counted = driver
            .typing()
            .count_kept_mut()
            .found_definition_begins(type_);
        let answer = Self::definition_walk(driver, walk).and_then(|walked| {
            driver.typing().defined(subject, typed(&walked))?;
            Ok(walked)
        });
        driver
            .typing()
            .count_kept_mut()
            .found_definition_ends(counted);
        answer
    }

    /// The same rule where the type was found from the value: the driver
    /// walked the value as `subject`, inside `Check::found_definition`.
    fn defined(&mut self, subject: &Subject, typed: &Typed) -> Result<(), Wrong> {
        self.work.alive(subject.attempt())?;
        self.take_place(typed)?;
        let type_ = typed.type_();
        let value = self.value(typed).ok();
        // A cell of static memory: the checker computes the content it
        // starts with (`language/values.md`, `memory.static`). The value is
        // read for it only where a mention of the static cell stood at it.
        let stood = self.count_kept().static_at_value_since(subject.event());
        let cell = match (stood, value) {
            (true, Some(value)) => {
                self.counting().definition_computed(value, true);
                self.converting().static_called(value).ok().flatten()
            }
            _ => None,
        };
        let kind = match cell {
            Some((held, content)) => SubjectKind::Computed {
                type_: held,
                value: Some(content),
                content: true,
            },
            _ => SubjectKind::Computed {
                type_,
                value,
                content: false,
            },
        };
        self.count_kept_mut().take_subject(subject, kind);
        self.count_kept_mut().nothing_runs_since(subject.raised());
        Ok(())
    }

    /// Walks a part given to a name of `type_`, the driver's `walk`:
    /// where a driver binds the part in front of the statement in work,
    /// it stands as the value of that statement does
    /// (`Check::bind_type`), whatever position the statement in work
    /// stands in. O(1) beside `walk`.
    ///
    /// # Errors
    ///
    /// What the class of the type refuses, before anything is walked.
    pub fn given_to_name<D: Driver<'s>, T>(
        driver: &mut D,
        type_: Value,
        walk: impl FnOnce(&mut D) -> T,
    ) -> Result<T, Wrong> {
        let mut check = driver.typing();
        check
            .counting()
            .enter_held(type_, None, luminus_rules_use_count::log::Given::name())?;
        let opened = check.counting().bracket_opens();
        let answer = walk(driver);
        let mut check = driver.typing();
        if check.counting().bracket_closes(opened) {
            check.count_kept_mut().leave();
        }
        Ok(answer)
    }

    /// Marks where a part stands that is walked later. O(1).
    pub fn later(&mut self) -> Later {
        Later {
            count: self.count_kept_mut().count_stood(),
            raised: self.count_kept().raised_stood(),
            stood: self.stood(),
            refined: self.converting().refinement(),
            attempt: self.work.attempt_now(),
        }
    }

    /// Walks a part where `later` marked it, the driver's `walk`, given
    /// what was kept with it: the events of the walk are replayed there,
    /// and the walk stands as the part stood, in the bodies and the
    /// entries of labels it stood in (`Check::stand_where`) and under the
    /// refinement in force there, which is in force again after. What was
    /// walked before and kept with `later` was made in the position this
    /// stands the walk in again. What the walk answered, and whether a
    /// call that is no term was typed in it, which is not told the
    /// statement around. O(1) beside `walk` and the bodies around.
    ///
    /// # Errors
    ///
    /// `Malformed` where the part stood in a statement that ended, and
    /// nothing is walked.
    pub fn resumed<D: Driver<'s>, K, T>(
        driver: &mut D,
        later: Later,
        kept: K,
        walk: impl FnOnce(&mut D, K) -> T,
    ) -> Result<(T, WalkGave), Wrong> {
        let resuming = driver.typing().resume_begins(&later)?;
        let answer = walk(driver, kept);
        Ok(driver.typing().resume_ends(resuming, answer))
    }

    fn resume_begins(&mut self, later: &Later) -> Result<Resuming, Wrong> {
        self.work.alive(later.attempt)?;
        let aside = self.kept.bodies_mut().stand_where(later.stood)?;
        let refined = self.converting().refinement();
        self.converting().refine_to(later.refined);
        let count = self
            .count_kept_mut()
            .count_resumes(&later.count, &later.raised);
        let around = self.counting().raised();
        Ok(Resuming {
            count,
            around,
            aside,
            refined,
            opened: self.counting().bracket_opens(),
        })
    }

    /// The end of a walk taken up, in the reverse order of its beginning
    /// (`resume_begins`): the record of the count, opened last, closes
    /// first, while the bodies in work and the refinement of the walk
    /// still stand, so the record closes where it was opened; then the
    /// bodies around and the refinement around come back. Where the
    /// bracket does not close, the check is refused where the statement
    /// ends (`ends_outside_brackets`), and nothing is restored.
    fn resume_ends<T>(&mut self, resuming: Resuming, answer: T) -> (T, WalkGave) {
        let Resuming {
            count,
            around,
            aside,
            refined,
            opened,
        } = resuming;
        if !self.counting().bracket_closes(opened) {
            let gave = self.counting().walk_gave(Verdict::Term, Vec::new(), false);
            return (answer, gave);
        }
        // Read where the walk stood, before the count stands where the
        // driver does again: what the walk raised is told to its own
        // statement by what it gave, and not to the statement around.
        let new_value_stands = self.count_kept().position_here().new_value_stands();
        let members = self.count_kept().undecided_since(around).to_vec();
        let verdict = self.count_kept().verdict_since(around);
        self.counting().count_resumed(count);
        self.kept.bodies_mut().stand_back(aside);
        self.converting().refine_to(refined);
        let gave = self
            .counting()
            .walk_gave(verdict, members, new_value_stands);
        (answer, gave)
    }

    /// Walks what stands nowhere, the driver's `walk`: a question a
    /// search asks, as whether a proof is found, whose events are none of
    /// the term written. Its events are placed nowhere once it is done,
    /// and its uses are spent on no path. O(the locals it used) beside
    /// `walk`.
    pub fn aside<D: Driver<'s>, T>(driver: &mut D, walk: impl FnOnce(&mut D) -> T) -> T {
        let apart = driver.typing().counting().apart_begins(false);
        let answer = walk(driver);
        let mut check = driver.typing();
        if let Some(logged) = check.counting().apart_ends(apart) {
            check.count_kept_mut().placed_nowhere(logged);
        }
        answer
    }

    /// Walks a part where the rule that takes it asked it, the driver's
    /// `walk`, in the position the rule entered: the events of its walk
    /// are a record of their own, which the part carries and the rule
    /// that takes it places where it stands (`Check::stands`). The engine
    /// may read a statement finished inside it before the rule takes it
    /// (`Check::count_finished`), so the rule takes it there, with
    /// nothing logged between. A part the walk gives that carries a
    /// record of its own stands as the whole of this walk: its record is
    /// placed at the end of this one. Every part a driver walks is walked
    /// so, or as `part_apart`. O(1) beside `walk`.
    ///
    /// # Errors
    ///
    /// What the walk refused.
    pub fn part<D: Driver<'s>, E>(
        driver: &mut D,
        walk: impl FnOnce(&mut D) -> Result<Typed, E>,
    ) -> Result<Typed, E> {
        let apart = driver.typing().counting().apart_begins(true);
        let walked = walk(driver);
        driver.typing().part_ends(apart, walked)
    }

    /// Walks a part whose place a later rule decides, the driver's
    /// `walk`, as the scrutinee of a `match` that rows take or an operand
    /// that is a part of the next: as `part`, but nothing inside it is
    /// read before it is taken, wherever and whenever that is. O(1)
    /// beside `walk`.
    ///
    /// # Errors
    ///
    /// What the walk refused.
    pub fn part_apart<D: Driver<'s>, C: luminus_terms::Checkable, E>(
        driver: &mut D,
        walk: impl FnOnce(&mut D) -> Result<Typed<C>, E>,
    ) -> Result<Typed<C>, E> {
        let apart = driver.typing().counting().apart_begins(false);
        let walked = walk(driver);
        driver.typing().part_ends(apart, walked)
    }

    /// Walks a part the checker computes, the driver's `walk`,
    /// `constant e` where its type is found from it: its value is then
    /// bound in front of its statement as a constant
    /// (`Check::bind_in_front`). A part of its own: its events, the
    /// standing among them, stand where the statement that binds it
    /// takes it, and what the part computes to is what its standing
    /// computed. O(1) beside `walk` and reading its value.
    ///
    /// # Errors
    ///
    /// What the walk refused.
    pub fn computed<D: Driver<'s>, E>(
        driver: &mut D,
        walk: impl FnOnce(&mut D) -> Result<Typed, E>,
    ) -> Result<Typed, E> {
        Self::computed_as(driver, Computes::Always, walk)
    }

    /// Walks a constant a part wrote, where the paths of the part meet,
    /// as `computed` does: a branch the checker does not decide on the
    /// spine of its value is the path it was written on
    /// (`Computes::Meeting`, LUS2034).
    ///
    /// # Errors
    ///
    /// What the walk refused.
    pub fn met<D: Driver<'s>, E>(
        driver: &mut D,
        walk: impl FnOnce(&mut D) -> Result<Typed, E>,
    ) -> Result<Typed, E> {
        Self::computed_as(driver, Computes::Meeting, walk)
    }

    fn computed_as<D: Driver<'s>, E>(
        driver: &mut D,
        computes: Computes,
        walk: impl FnOnce(&mut D) -> Result<Typed, E>,
    ) -> Result<Typed, E> {
        let mut check = driver.typing();
        let apart = check.counting().apart_begins(true);
        let entry = check.counting().enter_constant(Value::sort(None), computes);
        let opened = check.counting().bracket_opens();
        let walked = walk(driver);
        let mut check = driver.typing();
        if !check.counting().bracket_closes(opened) {
            return walked;
        }
        if let Ok(typed) = &walked {
            check.stands_inside(typed);
            if let Ok(value) = check.value(typed) {
                check
                    .count_kept_mut()
                    .constant_ends(entry, value, typed.type_());
            }
        }
        check.count_kept_mut().leave();
        check.part_ends(apart, walked)
    }

    /// Writes a statement bound in front of the statement in work, which
    /// began at `depth`, by the driver's `write`: what is logged while it
    /// writes stands where the statement in work began, outside every
    /// position entered since, as the rules walk it among the statements
    /// of its sequence (`Event::Front`). So the log of a sequence is one
    /// whichever run wrote it. A part walked in it stands in it where it
    /// is walked, and the statement that binds it is written into it.
    /// O(1) beside `write`.
    pub fn in_front<D: Driver<'s>, T>(
        driver: &mut D,
        depth: StatementDepth,
        write: impl FnOnce(&mut D) -> T,
    ) -> T {
        let mut check = driver.typing();
        let front = check.count_kept_mut().front_begins(depth);
        let opened = check.counting().bracket_opens();
        let written = write(driver);
        let mut check = driver.typing();
        if check.counting().bracket_closes(opened) && front.is_some() {
            check.count_kept_mut().front_ends();
        }
        written
    }

    /// Walks the body of another member of the block, written inside the
    /// member in work, the driver's `walk`, as `Check::definition_body` walks one:
    /// a function given as a field of a record at the top level, written
    /// as a member of its own. What the function runs is a reason of that
    /// member alone, and what it logged is no part of the part around it,
    /// which is as whole as it was. O(1) beside `walk`.
    pub fn member_inside<D: Driver<'s>, T>(
        driver: &mut D,
        member: Member,
        walk: impl FnOnce(
            &mut D,
            crate::kernel::termination::bodies::AwaitedBody,
            crate::kernel::termination::bodies::AwaitedSignature,
        ) -> T,
    ) -> T {
        let mut check = driver.typing();
        let whole = check.count_kept().given_whole();
        check.count_kept_mut().member_inside_begins(member, whole);
        let opened = check.counting().bracket_opens();
        let answer = Self::definition_body(driver, member, walk);
        let mut check = driver.typing();
        if check.counting().bracket_closes(opened) {
            check.count_kept_mut().member_inside_ends();
        }
        answer
    }

    /// Walks the body of a definition of the block in work, the
    /// driver's `walk` (`log.rs`, `Driver`): the calls in it are of
    /// `member`. Where the body is a function, the rule of that one
    /// function is given the `AwaitedBody`, and its binders are then the
    /// parameters its calls are compared with; where the walk begins
    /// with the declared type of the member, a function type as written,
    /// the rule of that one function type is given the
    /// `AwaitedSignature`. What is not given is dropped, and no rule
    /// takes it. O(1) beside `walk`.
    pub fn definition_body<D: Driver<'s>, T>(
        driver: &mut D,
        member: Member,
        walk: impl FnOnce(&mut D, AwaitedBody, AwaitedSignature) -> T,
    ) -> T {
        let mut check = driver.typing();
        let body = check.kept.bodies_mut().body_begins(Body::Member(member));
        let signature = AwaitedSignature {
            serial: body.serial,
        };
        let opened = check.counting().bracket_opens();
        let answer = walk(driver, body, signature);
        let mut check = driver.typing();
        if check.counting().bracket_closes(opened) {
            check.kept.bodies_mut().body_ends();
        }
        answer
    }

    /// Asks of a pair as it was asked, the driver's `inside`: with levels
    /// set aside where they were. O(1) beside `inside`.
    pub fn as_asked<D: Driver<'s>, T>(
        driver: &mut D,
        pair: &Undecided,
        inside: impl FnOnce(&mut D) -> T,
    ) -> T {
        let mut check = driver.typing();
        if pair.levels_aside {
            check.conversion.comparisons_levels_aside(true);
        }
        let opened = check.counting().bracket_opens();
        let answer = inside(driver);
        let mut check = driver.typing();
        if check.counting().bracket_closes(opened) && pair.levels_aside {
            check.conversion.comparisons_levels_aside(false);
        }
        answer
    }

    /// Asks a question at last, the driver's `inside`, as the end of a
    /// definition asks the comparisons still waiting, and the pairs it
    /// leaves blocked gone on from at last too: two calls of one
    /// definition that wait are compared by their arguments inside it.
    /// O(1) beside `inside`.
    pub fn at_last<D: Driver<'s>, T>(driver: &mut D, inside: impl FnOnce(&mut D) -> T) -> T {
        let mut check = driver.typing();
        let around = check.conversion.comparing_at_last(true);
        let opened = check.counting().bracket_opens();
        let answer = inside(driver);
        let mut check = driver.typing();
        if check.counting().bracket_closes(opened) {
            check.conversion.comparing_at_last(around);
        }
        answer
    }

    /// Asks a comparison again, the driver's `inside`, under the
    /// refinement it was asked under, and comes back to the one in force
    /// before: a comparison kept is asked again where alone its answer
    /// holds, whatever is in force where it is taken up. O(the
    /// refinements between the two, both ways) beside `inside`.
    ///
    /// # Errors
    ///
    /// `Misplaced` where it was asked in an attempt given up, and nothing
    /// is run.
    pub fn where_asked<D: Driver<'s>, T>(
        driver: &mut D,
        comparison: &Comparison,
        inside: impl FnOnce(&mut D) -> T,
    ) -> Result<T, Wrong> {
        let mut check = driver.typing();
        check.work.alive(comparison.attempt())?;
        let around = check.converting().refinement();
        check.converting().refine_to(comparison.refined());
        let opened = check.counting().bracket_opens();
        let answer = inside(driver);
        let mut check = driver.typing();
        if check.counting().bracket_closes(opened) {
            check.converting().refine_to(around);
        }
        Ok(answer)
    }
}

/// A walk taken up where `later` marked it (`Check::resumed`): what the
/// count stood at around it.
struct Resuming {
    count: luminus_rules_use_count::log::CountResumed,
    around: Raised,
    aside: crate::kernel::termination::bodies::SetAside,
    refined: Option<crate::value::Refinement>,
    opened: Opened,
}

/// A part a driver walks later than where it stands: where its events
/// go in the log, and where it stood. A driver that reads a source asks
/// for one where a part waits on an unknown, and walks the part inside
/// `Check::resumed` once it can. Where it stood is every state the rules
/// log by: the positions around it, erased and tracked functions and
/// those the checker runs, the bodies and the entries of labels in work
/// (`bodies.rs`, `Stood`), the refinement in force, what its statement
/// had raised (`RaisedStood`), and the lambdas
/// open and the type position around; the walk taken up stands there
/// again, whatever stands where it is taken up. It is not `Copy`, and
/// `Check::resumed` takes it: a walk is taken up once. It is `Clone` for
/// a driver that keeps it where an attempt given up may take the walk
/// back, as the entry of an unknown does, which clones it to take it up.
#[derive(Clone, Debug)]
#[must_use]
pub struct Later {
    /// Where the count stood at the part (`CountStood`).
    count: luminus_rules_use_count::log::CountStood,
    /// What the statement it stood in had raised there (`RaisedStood`).
    raised: luminus_rules_use_count::log::RaisedStood,
    stood: crate::kernel::termination::bodies::Stood,
    /// What the branches around it had learned: the walk taken up learns
    /// it again, and no more.
    refined: Option<crate::value::Refinement>,
    /// The attempt it was made in (`Attempts`): taken up nowhere where
    /// that attempt was given up.
    attempt: u32,
}

impl Later {
    /// The `Part` event that stands for the part in the log, none where
    /// it is erased: what the path to it read is the log before it.
    #[must_use]
    pub fn stands_at(&self) -> Option<u32> {
        self.count.stands_at()
    }
}

impl<'s> Typing<'_, 's> {
    /// Closes the record of a part, with what its walk answered: the
    /// part carries the record (`Check::part`).
    fn part_ends<C: luminus_terms::Checkable, E>(
        &mut self,
        apart: Apart,
        walked: Result<Typed<C>, E>,
    ) -> Result<Typed<C>, E> {
        let walked = walked.map(|typed| self.carried_stands(typed));
        let logged = self.counting().apart_ends(apart);
        walked.map(|typed| typed.walked_apart(logged))
    }
}

/// Whoever drives the rules, which lends them its check around code of
/// its own. What the check does around a driver's code is a bracket: a
/// statement in front (`Check::in_front`), a part walked in a record of
/// its own (`Check::part`, `Check::part_apart`, `Check::computed`), a
/// question aside (`Check::aside`), the value of a definition
/// (`Check::definition_walk`), a part given to a name
/// (`Check::given_to_name`), a walk taken up where it stood
/// (`Check::resumed`), and a question asked at last or as it was asked
/// (`undecided.rs`). Each is one function of the rules, given the driver
/// and its code: it opens the bracket, runs the code with the driver,
/// and closes the bracket with what the code answered, on every path,
/// a failure and a `?` included, as Lean's `MetaM` closes
/// `withNewMCtxDepth` in a `finally`. The code is given the driver
/// whole, the check with the driver's own state, and the rules take of
/// what it answers only a `Typed`, which only a rule makes, or nothing.
/// So a bracket is never left open or closed out of turn by its driver.
///
/// An attempt is a bracket too (`attempts.rs`): it marks the driver's own
/// state beside the check (`attempt_marks`), and keeps it or takes it
/// back with the check's. A driver that keeps nothing beside the check
/// marks nothing (`Mark = ()`).
pub trait Driver<'s>: HoldsTyping<'s> {
    /// Where the driver's own state stood as an attempt opened.
    type Mark;

    /// Takes what the rules told the driver, before an attempt marks the
    /// rules: what was told before it is the driver's outside it.
    fn before_attempt(&mut self) {}

    /// Marks the driver's own state as an attempt opens, after the check.
    fn attempt_marks(&mut self) -> Self::Mark;

    /// The attempt ends, before anything it did is kept or taken back:
    /// what the rules made inside it is the driver's inside it.
    fn attempt_ends(&mut self) {}

    /// Keeps what the attempt did of the driver's own state, before the
    /// check keeps its own.
    fn attempt_kept(&mut self, mark: Self::Mark);

    /// Takes back what the attempt did of the driver's own state, before
    /// the check takes back its own.
    fn attempt_given_up(&mut self, mark: Self::Mark);

    /// What the driver keeps beside the check follows it, once an
    /// attempt was given up.
    fn after_given_up(&mut self) {}
}

/// The check keeps nothing beside itself.
impl<'s> Driver<'s> for Typing<'_, 's> {
    type Mark = ();

    fn attempt_marks(&mut self) {}

    fn attempt_kept(&mut self, (): ()) {}

    fn attempt_given_up(&mut self, (): ()) {}
}

//! What a statement and a block owe where they end, and the admission of
//! a block from the check that wrote it.
//!
//! The rules log what each body does as they type it: what it runs
//! (`count.rs`, the reasons), what it mentions of its own cycle
//! (`termination.rs`) and where it holds what may not end (`holds.rs`).
//! A statement ends in one function (`statement_ends`, or
//! `statement_fails`): the body of each definition it wrote is written,
//! the count of uses of what it walked is settled, and its logs are kept
//! under the member whose body the rules began first in it (`typing`),
//! which the rules know and nobody names. A body written again (a cycle
//! walked again with a fuel) replaces what the first walk logged of its
//! definition. Whoever writes the block searches with those logs and
//! states what it found: whether each definition is an action, the lists
//! its calls go down by, the places it holds.
//!
//! A block ends in two functions. `block_ends` runs, once, every
//! judgment the block owes where it ends: what the classes owed of a
//! `type` that lacked constructors, the class and the proposition of
//! each `type` not final when it was written, positivity and what a
//! field holds of its thread, the copies the block demands, and each
//! statement the block makes of its definitions against the logs. Its
//! answer holds what each judgment refused, for whoever writes the block
//! to say, and which writer it judged and what that stood at. `admit` is
//! given that answer with the check, by value: a block where something
//! stands refused, judged over another writer or changed since, or with
//! a member a statement that failed left, is not admitted; one that stands is frozen and admitted with the levels
//! its check kept (`admitted.rs`). A block whoever writes it said an
//! error about ends as given up (`end_given_up`), and is frozen bare. These
//! are the one way an `Admitted` is made of a block in work; a `type`
//! set apart in a block of its own is admitted the same way, at once
//! (`shape_apart`).
//!
//! Time: O(the logs kept) for a statement beside the replay of its
//! count; for a definition that holds places, the product of those logged
//! and those stated (`stated_holds`); and what each judgment costs, once
//! for the block. Space: the logs of the block.

use std::sync::Arc;

use luminus_structures::Set;
use luminus_terms::{Block, Declaration, Holds, Member, Read, Site};

use crate::rules::action::Reason;
use crate::rules::admitted::{Admissions, Refused, Shown};
use crate::rules::check::Check;
use crate::rules::copies::{CopiesWalked, Cycles};
use crate::rules::count::Fault;
use crate::rules::holds::HoldsQuestion;
use crate::rules::run::{Refusal, Wrong};
use crate::rules::stated::StatedRow;
use crate::rules::termination::CycleMention;
use crate::rules::typed::Typed;
use crate::rules::value::{Environment, Region};
use crate::writer::builder::NotFrozen;

/// What the statements that ended logged, kept until the block ends.
#[derive(Default)]
pub(crate) struct Ended {
    reasons: Vec<(Member, Reason)>,
    not_ending: Vec<(Member, Holds)>,
    mentions: Vec<CycleMention>,
    /// Each `type` whose class and proposition were not final when it
    /// had its last constructor: they are asked where the block ends.
    formers: Vec<Member>,
    /// Every row the rules asked in the block (`take_rows_asked`).
    pub(crate) rows_asked: Set<StatedRow>,
    /// How many members the block had when the last statement ended.
    members_before: usize,
    /// The member whose body the rules began first in the statement in
    /// work (`termination.rs`, `body_begins`).
    pub(crate) typing: Option<Member>,
    /// Whether the judgments where the block ends ran: they run once,
    /// over the logs of the whole block.
    judged: bool,
}

/// What a statement that stood logged, for whoever searches with it.
pub struct StatementEnded {
    /// What the classes and the count of uses refuse of what the
    /// statement walked, in the order of the log.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a type no typed term has.
    pub faults: Result<Vec<Fault>, Wrong>,
    /// Each reason for a member to be an action.
    pub reasons: Vec<(Member, Reason)>,
    /// Each place a body held what may not end, with its definition.
    pub not_ending: Vec<(Member, Holds)>,
    /// What the bodies held of definitions whose places were not stated
    /// yet.
    pub asked: Vec<HoldsQuestion>,
    /// The mentions of definitions whose cycle was not whole.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub mentions: Result<Vec<CycleMention>, Wrong>,
}

/// What the judgments a block owes where it ends answered
/// (`Check::block_ends`), for whoever writes the block to say, and
/// for `Check::admit`.
pub struct BlockEnd {
    /// What the classes owed of a `type` that lacked constructors refuse.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub owed: Result<Vec<Fault>, Wrong>,
    /// Each `type` whose stated class or proposition does not hold.
    pub formers: Vec<(Member, Refusal)>,
    /// The constructor and the field where a `type` of the block is not
    /// strictly positive, none for its result.
    ///
    /// # Errors
    ///
    /// The unknown a field waits on, and the bound of the check.
    pub positive: Result<Option<(Member, Option<u32>)>, Refusal>,
    /// The constructor and the field that holds a value of its thread.
    ///
    /// # Errors
    ///
    /// As `positive`.
    pub of_its_thread: Result<Option<(Member, u32)>, Refusal>,
    /// The copies the block demands, walked; none where an instance
    /// binder grows around a cycle, which `stated` refuses.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub copies: Result<CopiesWalked, Wrong>,
    /// What the block states of its definitions, held against what
    /// their statements logged.
    ///
    /// # Errors
    ///
    /// The first statement that does not stand, with its member.
    pub stated: Result<(), Refused>,
    /// The writer the judgments ran over, and what it stood at then.
    changes: (u64, u64),
}

impl BlockEnd {
    /// What the judgments refused first, where one did. A fault that is
    /// a warning refuses nothing.
    #[must_use]
    pub fn refused(&self) -> Option<Refused> {
        let refused = |member, reason| Some(Refused { member, reason });
        let wrong = |refusal: &Refusal| match refusal {
            Refusal::Wrong(wrong) | Refusal::Differs(wrong, _) => *wrong,
            Refusal::Stuck(_) => Wrong::Malformed,
        };
        match &self.owed {
            Err(wrong) => return refused(None, *wrong),
            Ok(faults) => {
                if let Some(fault) = faults.iter().find(|fault| !fault.kind.is_warning()) {
                    return refused(None, Wrong::Fault(fault.kind));
                }
            }
        }
        if let Some((former, refusal)) = self.formers.first() {
            return refused(Some(*former), wrong(refusal));
        }
        match &self.positive {
            Err(refusal) => return refused(None, wrong(refusal)),
            Ok(Some((constructor, _))) => return refused(Some(*constructor), Wrong::Positivity),
            Ok(None) => {}
        }
        match &self.of_its_thread {
            Err(refusal) => return refused(None, wrong(refusal)),
            Ok(Some((constructor, _))) => {
                return refused(Some(*constructor), Wrong::OfItsThreadStored);
            }
            Ok(None) => {}
        }
        match &self.copies {
            Err(wrong) => return refused(None, *wrong),
            Ok(walked) => {
                if let Some((fails, member, _)) = walked.stopped.first() {
                    return refused(*member, Wrong::CopyFails(fails.stopped()));
                }
            }
        }
        self.stated.err()
    }
}

/// A block frozen where its check ended: its members numbered anew, the
/// site each site it was written with has, which of the groups given
/// were set apart, and the block, admitted where it stood.
pub struct Frozen {
    /// The member each member of the block in work is, none where it was
    /// set apart.
    pub members: Vec<Option<Member>>,
    pub sites: Vec<Option<Site>>,
    /// Which of the groups given were set apart, by their place there,
    /// in the order set apart.
    pub set_apart: Vec<usize>,
    /// The block, and whether it was admitted.
    pub shown: Shown,
}

impl<'s> Check<'s> {
    /// The statement in work ended, and stood: `bodies` holds the body
    /// of each definition it wrote, a part a rule typed, each of a member
    /// it reserved or of the member whose body the rules began first in
    /// it. Each body is written: the body of a member declared ahead, or
    /// the new body of a definition, whose logs from before are dropped.
    /// The count of uses of what the statement walked is settled, and
    /// what it logged is kept for the end of the block, under the member
    /// the rules began first. Each member it declared that gives a proof
    /// at any arguments is stated so.
    ///
    /// # Errors
    ///
    /// `Malformed` where a body is of a member the statement did not
    /// reserve or declare ahead, and nothing of the statement is ended.
    pub fn statement_ends(&mut self, bodies: &[(Member, Typed)]) -> Result<StatementEnded, Wrong> {
        let typing = self.ended.typing;
        let before = self.ended.members_before;
        let mut rewritten = Vec::new();
        for (member, _) in bodies {
            let own = Some(*member) == typing || member.index() >= before;
            match self.work.declaration(*member) {
                Some(Declaration::Declared { .. }) if own => {}
                Some(Declaration::Definition { .. }) if own => rewritten.push(*member),
                _ => return Err(Wrong::Malformed),
            }
        }
        for (member, body) in bodies {
            self.work.define(*member, body);
        }
        let faults = self.settle();
        self.discard_count();
        // A body written again stands for its definition alone.
        let ended = &mut self.ended;
        ended.reasons.retain(|(of, _)| !rewritten.contains(of));
        ended.not_ending.retain(|(of, _)| !rewritten.contains(of));
        ended
            .mentions
            .retain(|mention| !rewritten.contains(&mention.caller));
        let reasons: Vec<(Member, Reason)> = self
            .take_reasons()
            .into_iter()
            .filter_map(|(of, reason)| Some((of.or(typing)?, reason)))
            .collect();
        let not_ending = self.take_not_ending();
        let asked = self.take_asked();
        let mentions = self.take_mentions();
        self.ended.reasons.extend_from_slice(&reasons);
        self.ended.not_ending.extend_from_slice(&not_ending);
        if let Ok(mentions) = &mentions {
            self.ended.mentions.extend_from_slice(mentions);
        }
        self.statement_closes();
        Ok(StatementEnded {
            faults,
            reasons,
            not_ending,
            asked,
            mentions,
        })
    }

    /// The statement in work failed: what it logged is dropped with it,
    /// and each member it reserved that has no body is one a statement
    /// that failed left, of the tuple type of no field, which is closed:
    /// nothing mentions it.
    pub fn statement_fails(&mut self) {
        self.discard_count();
        self.take_reasons();
        self.take_not_ending();
        self.take_asked();
        let _ = self.take_mentions();
        let left: Vec<Member> = self
            .work
            .members()
            .skip(self.ended.members_before)
            .filter(|&member| {
                matches!(
                    self.work.declaration(member),
                    None | Some(Declaration::Declared { .. })
                )
            })
            .collect();
        for member in left {
            self.work.fail(member, true);
        }
        self.statement_closes();
    }

    /// What every statement owes where it ends, stood or failed: each
    /// member it declared whose type has a proposition for its result is
    /// stated to give a proof at any arguments, which the rules read.
    fn statement_closes(&mut self) {
        let members: Vec<Member> = self
            .work
            .members()
            .skip(self.ended.members_before)
            .collect();
        for &member in &members {
            let Some(declaration) = self.work.declaration(member) else {
                continue;
            };
            let Ok(type_) = self.evaluate(declaration.type_(), Environment::EMPTY) else {
                continue;
            };
            if matches!(self.class_of(type_), Ok(class) if class.proposition) {
                self.work.state_gives_proof(member, true);
            }
        }
        self.ended.members_before += members.len();
        self.ended.typing = None;
    }

    /// Asks of a `type` that has its last constructor what its stated
    /// class and a `proposition` it states ask of its fields. Where what
    /// was read is not final, a `type` of the block that lacks
    /// constructors, it is asked again where the block ends.
    ///
    /// # Errors
    ///
    /// `MarkDoesNotFit`, `FieldNotObjective`, and what the classes refuse.
    pub fn former_ends(&mut self, former: Member) -> Result<(), Refusal> {
        let asked = self.answered(|check| {
            check
                .stated_class_fits(former)
                .and_then(|()| check.proposition_holds(former))
        });
        match asked {
            crate::rules::class::Answered::NotFinal(_) => {
                self.ended.formers.push(former);
                Ok(())
            }
            crate::rules::class::Answered::Final(asked) => asked,
        }
    }

    /// Runs, once, every judgment the block in work owes where it ends
    /// (the top of this module), once the driver has stated what it
    /// searched for. The answer holds what each refused. Asked again, it
    /// refuses the block: the logs the judgments read are spent.
    pub fn block_ends(&mut self) -> BlockEnd {
        if std::mem::replace(&mut self.ended.judged, true) {
            return BlockEnd {
                owed: Err(Wrong::Malformed),
                formers: Vec::new(),
                positive: Ok(None),
                of_its_thread: Ok(None),
                copies: Err(Wrong::Malformed),
                stated: Err(Refused {
                    member: None,
                    reason: Wrong::Malformed,
                }),
                changes: (self.work.serial(), self.work.changes()),
            };
        }
        let owed = self.settle_owed();
        let mut formers = Vec::new();
        for former in std::mem::take(&mut self.ended.formers) {
            let asked = self
                .stated_class_fits(former)
                .and_then(|()| self.proposition_holds(former));
            if let Err(refusal) = asked {
                formers.push((former, refusal));
            }
        }
        let own: Vec<Member> = self
            .work
            .members()
            .filter(|&member| {
                matches!(
                    self.work.declaration(member),
                    Some(Declaration::Former { .. })
                )
            })
            .collect();
        let positive = self.positive(&own);
        let of_its_thread = match positive {
            Ok(None) => self.stored_of_its_thread(&own),
            _ => Ok(None),
        };
        let ended = std::mem::take(&mut self.ended);
        let grows = instances_grow(&ended.mentions);
        let copies = match grows {
            true => {
                self.take_demanded();
                Ok(CopiesWalked {
                    stopped: Vec::new(),
                    crossed: Vec::new(),
                })
            }
            false => self.copies_demanded(),
        };
        let stated = self.block_stated(&ended, grows);
        self.ended.rows_asked = ended.rows_asked;
        self.ended.judged = true;
        BlockEnd {
            owed,
            formers,
            positive,
            of_its_thread,
            copies,
            stated,
            changes: (self.work.serial(), self.work.changes()),
        }
    }

    /// Ends the check and admits the block in work, given what its
    /// judgments answered where it ended (`block_ends`): it is frozen,
    /// with the groups of `apart` set apart (`freeze`), and admitted
    /// with the levels the check kept, where every judgment stood, over
    /// this check, nothing changed since, and the check kept levels; it
    /// is frozen and refused otherwise. Gives back the region, for the
    /// next check.
    ///
    /// # Errors
    ///
    /// What `freeze` refuses.
    pub fn admit(
        mut self,
        end: BlockEnd,
        admissions: &mut Admissions,
        apart: &[(Vec<Member>, Arc<Block>)],
    ) -> (Result<Frozen, NotFrozen>, Region) {
        let refused = end.refused().or_else(|| {
            (end.changes != (self.work.serial(), self.work.changes())).then_some(Refused {
                member: None,
                reason: Wrong::Malformed,
            })
        });
        let levels = self.take_levels();
        self.take_rows_asked();
        let asked: Vec<StatedRow> = self.ended.rows_asked.iter().copied().collect();
        let rows = self.stated;
        if refused.is_some() || levels.is_none() {
            self.give_up_open();
        }
        let (frozen, region) = self.freeze(apart);
        let frozen = frozen.map(|(frozen, set_apart)| {
            let shown = match (refused, levels) {
                (None, Some(levels)) => {
                    admissions.admit_block(frozen.block, (rows, &asked), levels, &frozen.sites)
                }
                (refused, _) => Shown {
                    block: Arc::new(frozen.block),
                    admitted: Err(refused.unwrap_or(Refused {
                        member: None,
                        reason: Wrong::Failed,
                    })),
                    blamed: None,
                },
            };
            Frozen {
                members: frozen.members,
                sites: frozen.sites,
                set_apart,
                shown,
            }
        });
        (frozen, region)
    }

    /// Ends the check as given up: whoever writes the block said an
    /// error about it, and it is frozen bare, with what it left open
    /// given up, the groups of `apart` set apart. Gives back the region,
    /// for the next check.
    ///
    /// # Errors
    ///
    /// What `freeze` refuses.
    pub fn end_given_up(
        mut self,
        apart: &[(Vec<Member>, Arc<Block>)],
    ) -> (Result<Frozen, NotFrozen>, Region) {
        self.give_up_open();
        let (frozen, region) = self.freeze(apart);
        let frozen = frozen.map(|(frozen, set_apart)| Frozen {
            members: frozen.members,
            sites: frozen.sites,
            set_apart,
            shown: Shown {
                block: Arc::new(frozen.block),
                admitted: Err(Refused {
                    member: None,
                    reason: Wrong::Failed,
                }),
                blamed: None,
            },
        });
        (frozen, region)
    }

    /// Sets a group of members of the block in work apart in a block of
    /// its own, the block of a shape (`Admissions::admit_shape`): a
    /// `type` that nothing binds, with its constructors, which has its
    /// last one and mentions no other member of the block. The block of
    /// the shape the run holds already, where one does; otherwise the
    /// group is judged as a block owes where it ends, its former's class,
    /// proposition, positivity and what a field holds of its thread, and
    /// admitted with the levels the check kept so far. From here on the
    /// check reads the sort of the `type` as that block states it
    /// (`close_sorts`). `before` holds the groups set apart before, each
    /// with its block; `extra` is what the proposer adds to the key of
    /// the shape. Gives the block shown, with the site each site of the
    /// block in work has there; none where the group mentions another
    /// member of the block.
    pub fn shape_apart(
        &mut self,
        group: &[Member],
        before: &[(&[Member], &Arc<Block>)],
        extra: Vec<u8>,
        admissions: &mut Admissions,
    ) -> Option<(Shown, Vec<Option<Site>>)> {
        let (block, sites) = self.work.freeze_group(group, before).ok()?;
        let former = *group.first()?;
        let shown = match admissions.held_shape(&block, &extra) {
            Some(held) => held,
            None => {
                let judged = self.shape_judged(former);
                match (judged, self.levels_set_apart()) {
                    (Ok(()), Some(levels)) => admissions.admit_shape(block, extra, levels, &sites),
                    (judged, _) => Shown {
                        block: Arc::new(block),
                        admitted: Err(Refused {
                            member: Some(former),
                            reason: judged.err().unwrap_or(Wrong::Failed),
                        }),
                        blamed: None,
                    },
                }
            }
        };
        self.close_sorts(&sites);
        Some((shown, sites))
    }

    /// What the block of a shape owes of its former, asked once it has
    /// its last constructor.
    fn shape_judged(&mut self, former: Member) -> Result<(), Wrong> {
        let wrong = |refusal: Refusal| match refusal {
            Refusal::Wrong(wrong) | Refusal::Differs(wrong, _) => wrong,
            Refusal::Stuck(_) => Wrong::Malformed,
        };
        self.stated_class_fits(former)
            .and_then(|()| self.proposition_holds(former))
            .map_err(wrong)?;
        if self.positive(&[former]).map_err(wrong)?.is_some() {
            return Err(Wrong::Positivity);
        }
        if self
            .stored_of_its_thread(&[former])
            .map_err(wrong)?
            .is_some()
        {
            return Err(Wrong::OfItsThreadStored);
        }
        Ok(())
    }

    /// Holds what the block in work states of each definition against
    /// what its statements logged: how it ends, what it holds that may
    /// not end, whether it is an action, and that no instance binder
    /// grows around a cycle (`grows`); and that no statement that failed
    /// left a member.
    fn block_stated(&mut self, ended: &Ended, grows: bool) -> Result<(), Refused> {
        let members: Vec<Member> = self.work.members().collect();
        let refused = |member| {
            move |reason| Refused {
                member: Some(member),
                reason,
            }
        };
        for member in members {
            if self.work.failed().contains(&member) {
                return Err(refused(member)(Wrong::Failed));
            }
            let Some(Declaration::Definition { type_, .. }) = self.work.declaration(member) else {
                continue;
            };
            self.stated_termination(member, &ended.mentions)
                .map_err(refused(member))?;
            self.stated_holds(member, &ended.not_ending)
                .map_err(refused(member))?;
            let mut reasons: Vec<Reason> = ended
                .reasons
                .iter()
                .filter(|(of, _)| *of == member)
                .map(|(_, reason)| *reason)
                .collect();
            // Its type is a reason of its own, read off the type it
            // declares.
            let by_type = self
                .evaluate(type_, Environment::EMPTY)
                .map_err(Refusal::from)
                .and_then(|type_| self.acts_by_type(type_))
                .map_err(|refusal| match refusal {
                    Refusal::Wrong(reason) | Refusal::Differs(reason, _) => reason,
                    Refusal::Stuck(_) => Wrong::Malformed,
                })
                .map_err(refused(member))?;
            if by_type {
                reasons.push(Reason::Own);
            }
            self.stated_action(member, &reasons)
                .map_err(refused(member))?;
        }
        if grows {
            let member = instances_growing(&ended.mentions).first().copied();
            return Err(Refused {
                member,
                reason: Wrong::InstanceGrows,
            });
        }
        Ok(())
    }
}

/// The members around whose cycle an instance binder grows, by the
/// mentions logged.
fn instances_growing(mentions: &[CycleMention]) -> Vec<Member> {
    let mut instances = Cycles::default();
    for mention in mentions {
        for handed in &mention.handed {
            instances.hands(
                (mention.caller, handed.from),
                (mention.callee, handed.to),
                handed.grows,
                mention.caller,
            );
        }
    }
    instances.growing()
}

/// Whether an instance binder grows around a cycle, by the mentions
/// logged.
fn instances_grow(mentions: &[CycleMention]) -> bool {
    !instances_growing(mentions).is_empty()
}

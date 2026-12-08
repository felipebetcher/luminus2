//! The copies a block demanded, walked each once in a check: a copy
//! walked before answers as it did (`copies.rs`). Where the block holds
//! `main` of a build, the walk of the build starts at its copy, and
//! demands every definition that runs it reaches, each once: a callee
//! with no instance binder as the copy whose every value is none, and a
//! definition named as a value as a call of it would. A check that is no
//! build walks only the copies the block demanded.
//!
//! Time: for each copy demanded, the walk of it and of the copies it
//! demands, and its comparison with the copies of its member walked so
//! far. Space: the copies walked and a work list of those waiting.

use super::{Copied, Copies, CopiesWalked, CopyFails};
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::KnownForRules;
use luminus_rules_conversion::rules_only::QuestionsForRules;
use luminus_rules_use_count::layer::HoldsCountKept;

use crate::admission::check::Check;
use crate::value::{RigidNode, Value};
use luminus_rules_block_in_work::run::{Refusal, Wrong};
use luminus_rules_conversion::undecided::Conversion;
use luminus_rules_use_count::faults::StuckAt;
use luminus_rules_use_count::replay::compiled::Copy;

impl<'s> Check<'s> {
    /// Walks each copy the block demanded, and the copies they demand,
    /// each once: what stops the first that stops, with the member that
    /// demanded it and the place of its call; and each declared function
    /// they call, as it crosses. Asked when the block ends, once no cycle
    /// of it grows (LUS6004).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub(crate) fn copies_demanded(&mut self) -> Result<CopiesWalked, Wrong> {
        let demanded = self.count_kept_mut().take_demanded();
        let main = self.count_kept_mut().take_main();
        if demanded.is_empty() && main.is_none() {
            return Ok(CopiesWalked {
                stopped: Vec::new(),
                crossed: Vec::new(),
            });
        }
        let layout = self.converting().layout_member()?;
        let layout = layout
            .map(|node| self.machine.member_at(&self.writer, node))
            .transpose()?;
        let mut copies = Copies::default();
        let mut stopped = Vec::new();
        let mut crossed = Vec::new();
        for (copy, member, place) in demanded {
            let copied = self.copied((layout, false), copy, &mut copies)?;
            crossed.extend(copied.crossed.into_iter().map(|each| (each, place)));
            if let Some((fails, _)) = copied.stopped {
                stopped.push((fails, member, place));
            }
        }
        // The build's walk demands more of a copy than a check's, so a
        // copy walked by the one does not answer for the other.
        if let Some((copy, member, place)) = main {
            let copied = self.copied((layout, true), copy, &mut Copies::default())?;
            crossed.extend(copied.crossed.into_iter().map(|each| (each, place)));
            if let Some((fails, _)) = copied.stopped {
                stopped.push((fails, member, place));
            }
        }
        Ok(CopiesWalked { stopped, crossed })
    }

    /// Walks a copy and every copy it demands, each once in a check; a
    /// copy walked before answers as it did. `layout` is the member
    /// `layout`, none where the run has none, and no layout is asked;
    /// `in_build` says the walk is the build's, from `main`.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    // tidy(ends): each copy once in a check, by `walked_before`
    fn copied(
        &mut self,
        (layout, in_build): (Option<Value>, bool),
        copy: Copy,
        copies: &mut Copies,
    ) -> Result<Copied, Wrong> {
        let layout = match layout {
            Some(layout) => self
                .converting()
                .settled_head(layout)
                .map_err(Refusal::where_nothing_waits)?
                .member_applied(self.machine.region())
                .map(|rigid| RigidNode::new(rigid.mention(), None)),
            None => None,
        };
        let mut crossed = Vec::new();
        let mut work = vec![copy];
        while let Some(copy) = work.pop() {
            if let Some(stopped) = self.walked_before(&copy, copies)? {
                match stopped {
                    Some(fails) => {
                        return Ok(Copied {
                            stopped: Some((fails, copy.mention.global().member())),
                            crossed,
                        });
                    }
                    None => continue,
                }
            }
            let member = copy.mention.global().member();
            let walked = self.walk_copy((layout, in_build), &copy, &mut work, &mut crossed);
            let fails = match walked {
                Ok(fails) => fails,
                Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => return Err(wrong),
                Err(Refusal::Stuck(_)) => Some(CopyFails::Stuck(StuckAt::Unknown)),
            };
            copies.walked.push((copy, fails));
            if let Some(fails) = fails {
                return Ok(Copied {
                    stopped: Some((fails, member)),
                    crossed,
                });
            }
        }
        Ok(Copied {
            stopped: None,
            crossed,
        })
    }

    /// What a copy walked before in this check answered; none where it
    /// was not walked. O(the copies of its member walked, each value
    /// compared).
    fn walked_before(
        &mut self,
        copy: &Copy,
        copies: &Copies,
    ) -> Result<Option<Option<CopyFails>>, Wrong> {
        let global = copy.mention.global();
        'copies: for (walked, fails) in &copies.walked {
            let other = walked.mention.global();
            if other.source() != global.source()
                || other.member() != global.member()
                || walked.values.len() != copy.values.len()
            {
                continue;
            }
            for (left, right) in walked.values.iter().zip(&copy.values) {
                match (left, right) {
                    (None, None) => {}
                    (Some(left), Some(right)) => {
                        // A copy walked before is looked up, which solves
                        // nothing: conversion alone.
                        if self.converting().conversion(*left, *right)? != Conversion::Equal {
                            continue 'copies;
                        }
                    }
                    _ => continue 'copies,
                }
            }
            return Ok(Some(*fails));
        }
        Ok(None)
    }
}

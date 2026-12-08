//! The copies a block demanded, walked each once in a check: a copy
//! walked before answers as it did (`copies.rs`). Where the block holds
//! `main` of a build, the walk of the build starts at its copy, and
//! demands every definition that runs it reaches, each once: a callee
//! with no instance binder as the copy whose every value is none, and a
//! definition named as a value as a call of it would. That walk writes
//! the copies it walks (`writing.rs`). A check that is no build walks
//! only the copies the block demanded, and writes nothing.
//!
//! Once a copy's body is written, so is its frame: the layout of each
//! slot and of its result, laid out as `has_layout` lays it at the copy.
//!
//! Time: for each copy demanded, the walk of it and of the copies it
//! demands, the key of its values where they mention variables, and its
//! comparison with the copies of its member walked, or in a build
//! declared, so far; in a build, the layout of each slot,
//! once. Space: the copies walked and a work list of those waiting.

use super::writing::{Waiting, Work, Writing};
use super::{Copied, Copies, CopiesWalked, CopyFails};
use crate::value::Global;
use luminus_copies::{Data, Layout, Owner};
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::KnownForRules;
use luminus_rules_conversion::rules_only::QuestionsForRules;
use luminus_rules_use_count::layer::HoldsCountKept;
use luminus_structures::Id;
use luminus_terms::Declaration;

use crate::admission::check::Check;
use crate::value::{RigidNode, Value};
use luminus_copies::Node;
use luminus_rules_block_in_work::run::{Refusal, Wrong};
use luminus_rules_conversion::mentions::{Met, Walk};
use luminus_rules_conversion::rules_only::MentionsForRules;
use luminus_rules_conversion::undecided::Conversion;
use luminus_rules_layout::Laying;
use luminus_rules_layout::rules_only::LayoutForRules;
use luminus_rules_typing::layer::HoldsTyping;
use luminus_rules_typing::quote::{Escape, quote_over_variables};
use luminus_rules_use_count::faults::StuckAt;
use luminus_rules_use_count::replay::compiled::Copy;
use luminus_terms::Term;

/// A data symbol, and for a cell of static memory declared now, the value
/// it starts with and the node to write it at.
type DataSymbol = (Id<Data>, Option<(Value, Id<Node>)>);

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
                written: None,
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
            let copied = self.copied((layout, None), copy, &mut copies)?;
            crossed.extend(copied.crossed.into_iter().map(|each| (each, place)));
            if let Some((fails, _)) = copied.stopped {
                stopped.push((fails, member, place));
            }
        }
        // The build's walk demands more of a copy than a check's, so a
        // copy walked by the one does not answer for the other.
        let mut written = None;
        if let Some((copy, member, place)) = main {
            let mut writing = Writing::default();
            let copied = self.copied((layout, Some(&mut writing)), copy, &mut Copies::default())?;
            crossed.extend(copied.crossed.into_iter().map(|each| (each, place)));
            if let Some((fails, _)) = copied.stopped {
                stopped.push((fails, member, place));
            }
            written = Some(std::sync::Arc::new(writing.copies));
        }
        Ok(CopiesWalked {
            stopped,
            crossed,
            written,
        })
    }

    /// Walks a copy and every copy it demands, each once in a check; a
    /// copy walked before answers as it did. `layout` is the member
    /// `layout`, none where the run has none, and no layout is asked;
    /// `writing` is the build's, which walks from `main` and writes each
    /// copy it walks, each found once where it is demanded.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    // tidy(ends): each copy once in a check, by `walked_before`
    fn copied(
        &mut self,
        (layout, mut writing): (Option<Value>, Option<&mut Writing>),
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
        let written = match writing.as_deref_mut() {
            Some(writing) => {
                let owner = self.owner(copy.mention.global());
                let key = self.copy_key(&copy)?;
                Some(writing.declare((copy.clone(), key), owner))
            }
            None => None,
        };
        // What stops a function written in a body is said of the member
        // whose walk demanded it.
        let mut member = copy.mention.global().member();
        let mut work = vec![Waiting::Member(copy, written)];
        while let Some(waiting) = work.pop() {
            let copy = match waiting {
                Waiting::Member(copy, written) => (copy, written),
                Waiting::Function(closure, id) => {
                    let walked = self.walk_function(
                        (layout, writing.as_deref_mut()),
                        (closure, id),
                        &mut work,
                        &mut crossed,
                    );
                    if let Some(fails) = Self::fails_of(walked)? {
                        return Ok(Copied {
                            stopped: Some((fails, member)),
                            crossed,
                        });
                    }
                    continue;
                }
            };
            let (copy, written) = copy;
            // A build finds each copy once where it demands it.
            let key = match writing {
                Some(_) => None,
                None => self.copy_key(&copy)?,
            };
            if writing.is_none()
                && let Some(stopped) = self.walked_before((&copy, key), copies)?
            {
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
            member = copy.mention.global().member();
            let walked = self.walk_copy(
                (layout, writing.as_deref_mut()),
                (&copy, written),
                &mut work,
                &mut crossed,
            );
            let fails = Self::fails_of(walked)?;
            copies.walked.push((copy, key, fails));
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

    /// What stops a copy, from what its walk gave.
    fn fails_of(walked: Result<Option<CopyFails>, Refusal>) -> Result<Option<CopyFails>, Wrong> {
        match walked {
            Ok(fails) => Ok(fails),
            Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => Err(wrong),
            Err(Refusal::Stuck(_)) => Ok(Some(CopyFails::Stuck(StuckAt::Unknown))),
        }
    }

    /// What a copy walked before in this check answered; none where it
    /// was not walked. O(the copies walked, each compared).
    fn walked_before(
        &mut self,
        copy: (&Copy, Option<Term>),
        copies: &Copies,
    ) -> Result<Option<Option<CopyFails>>, Wrong> {
        for (walked, key, fails) in &copies.walked {
            if self.same_copy((walked, *key), copy)? {
                return Ok(Some(*fails));
            }
        }
        Ok(None)
    }

    /// Whether two copies are one: the member is one and each value
    /// converts. Where the values of both mention variables of the
    /// program, each is keyed by them written over a binder for each
    /// variable (`copy_key`), and two keys are one term where the values
    /// differ only in those variables: the copy reads each as a variable
    /// it knows nothing of (`language/values.md`, Keys). A copy is looked
    /// up, which solves nothing: conversion alone. O(the values
    /// compared), O(1) for two keys.
    fn same_copy(
        &mut self,
        (left, left_key): (&Copy, Option<Term>),
        (right, right_key): (&Copy, Option<Term>),
    ) -> Result<bool, Wrong> {
        let (one, other) = (left.mention.global(), right.mention.global());
        if one.source() != other.source()
            || one.member() != other.member()
            || left.values.len() != right.values.len()
        {
            return Ok(false);
        }
        if let (Some(left), Some(right)) = (left_key, right_key) {
            return Ok(left == right);
        }
        for (left, right) in left.values.iter().zip(&right.values) {
            match (left, right) {
                (None, None) => {}
                (Some(left), Some(right)) => {
                    if self.converting().conversion(*left, *right)? != Conversion::Equal {
                        return Ok(false);
                    }
                }
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    /// The key of a copy whose values mention variables of the program:
    /// its values written as one term over a binder for each variable, in
    /// the order met (`quote_over_variables`), which interning makes one
    /// term for one shape. None where they mention none, which conversion
    /// compares alone, or where a value cannot be written so, as one that
    /// waits on an unknown. O(the values as terms).
    fn copy_key(&mut self, copy: &Copy) -> Result<Option<Term>, Wrong> {
        let mut variables = Vec::new();
        let mut met = |found: Met| {
            if let Met::Local(local) = found
                && !variables.contains(&local)
            {
                variables.push(local);
            }
            false
        };
        let mut walk = Walk::new(&mut met);
        let values: Vec<Value> = copy.values.iter().flatten().copied().collect();
        for &value in &values {
            self.converting().mentions(&mut walk, value, false)?;
        }
        if variables.is_empty() {
            return Ok(None);
        }
        let mut positions = Vec::with_capacity(copy.values.len());
        for value in &copy.values {
            positions.push(match value {
                Some(value) => *value,
                None => Value::sort(None),
            });
        }
        match quote_over_variables(&mut self.typing(), &positions, &variables) {
            Ok(term) => Ok(Some(term)),
            Err(Escape::Wrong(wrong)) => Err(wrong),
            Err(_) => Ok(None),
        }
    }

    /// The id of a copy a build demands: the copy declared before that it
    /// is, or a new one, which goes on `work` to be walked.
    pub(super) fn copy_written(
        &mut self,
        writing: &mut Writing,
        copy: Copy,
        work: &mut Work,
    ) -> Result<Id<luminus_copies::Copy>, Wrong> {
        let key = self.copy_key(&copy)?;
        for index in 0..writing.declared_copies().len() {
            let (declared, declared_key, id) = &writing.declared_copies()[index];
            let (declared, declared_key, id) = (declared.clone(), *declared_key, *id);
            if self.same_copy((&declared, declared_key), (&copy, key))? {
                return Ok(id);
            }
        }
        let global = copy.mention.global();
        let owner = self.owner(global);
        let id = writing.declare((copy.clone(), key), owner);
        work.push(Waiting::Member(copy, Some(id)));
        Ok(id)
    }

    /// The id of a function written in a body that a value the checker
    /// computed carries, a closure: the copy declared before whose
    /// closure converts with it, or a new one, which goes on `work`.
    pub(super) fn function_written(
        &mut self,
        writing: &mut Writing,
        closure: Value,
        work: &mut Work,
    ) -> Result<Id<luminus_copies::Copy>, Wrong> {
        for index in 0..writing.functions_written().len() {
            let (declared, id) = writing.functions_written()[index];
            if self.converting().conversion(declared, closure)? == Conversion::Equal {
                return Ok(id);
            }
        }
        let id = writing.declare_function(closure);
        work.push(Waiting::Function(closure, id));
        Ok(id)
    }

    /// The member as the copies name it.
    pub(super) fn owner(&self, global: Global) -> Owner {
        Owner {
            block: self.machine.block_of(global).cloned(),
            member: global.member(),
        }
    }

    /// Writes the body of a copy, with the layout of each slot of its
    /// frame and of its result, where it gives one back: each written
    /// once in the build's layouts, none where it stays stuck.
    pub(super) fn write_copy_body(
        &mut self,
        layout: Option<RigidNode>,
        writing: &mut Writing,
        (copy, parameters, body): (Id<luminus_copies::Copy>, u32, Id<Node>),
        result: Option<Value>,
    ) -> Result<(), Wrong> {
        let slots = writing.slots();
        writing.copies.write_body(copy, (parameters, slots), body);
        let mut types: Vec<Option<Value>> =
            writing.slot_types().iter().copied().map(Some).collect();
        types.push(result);
        let mut frame = self.laid_in_build(layout, writing, &types)?;
        let result = frame.pop().flatten();
        writing.copies.write_frame(copy, &frame, result);
        Ok(())
    }

    /// The data symbol a value the checker computed is the address of,
    /// one for each member (`language/compilation.md`, Values): a cell of
    /// static memory, of the type it holds, with the value it starts
    /// with, given back with the node to write it at; or a declared value
    /// of type `Pointer(T)`, of `T`. None for any other value.
    ///
    /// # Errors
    ///
    /// The bound of the check.
    pub(super) fn data_symbol(
        &mut self,
        layout: Option<RigidNode>,
        writing: &mut Writing,
        value: Value,
    ) -> Result<Option<DataSymbol>, Refusal> {
        let Some(node) = self
            .converting()
            .weak_head(value)?
            .as_it_stands_or_fault()?
            .member_applied(self.machine.region())
        else {
            return Ok(None);
        };
        if node.given().count() > 0 {
            return Ok(None);
        }
        let owner = self.owner(node.global());
        if let Some(data) = writing.data_of(&owner) {
            return Ok(Some((data, None)));
        }
        let (held, first) = match self.converting().cell_of_static_memory(value)? {
            Some((type_, first)) => (type_, Some(first)),
            None => {
                let declared = self.machine.declaration(&self.writer, node.global());
                if declared.and_then(Declaration::external).is_none() {
                    return Ok(None);
                }
                let type_ = self.machine.declared_type(&self.writer, node.mention())?;
                let Some(held) = self.typing().pointed(type_)? else {
                    return Ok(None);
                };
                (held, None)
            }
        };
        let laid = self.laid_in_build(layout, writing, &[Some(held)])?;
        let at = first.map(|_| writing.copies.reserve());
        let data = writing.declare_data(Data {
            owner,
            layout: laid.first().copied().flatten(),
            value: at,
        });
        Ok(Some((data, first.zip(at))))
    }

    /// Lays out each type in the build's layouts as the copy's check
    /// asked: a constructor whose building waits on a variable may be
    /// built there (`has_layout`). None for one that stays stuck, and for
    /// each where the program has no layout to read.
    fn laid_in_build(
        &mut self,
        layout: Option<RigidNode>,
        writing: &mut Writing,
        types: &[Option<Value>],
    ) -> Result<Vec<Option<Id<Layout>>>, Wrong> {
        let words = match layout {
            Some(call) => self.converting().layout_words(call)?,
            None => None,
        };
        let mut laying = Laying::keeping_stuck();
        laying.layouts = Some(std::mem::take(writing.copies.layouts_mut()));
        let mut laid = Vec::with_capacity(types.len());
        for &type_ in types {
            laid.push(match (words, type_) {
                (Some(words), Some(type_)) => self
                    .converting()
                    .laid(words, type_, &mut laying)?
                    .and_then(|laid| laid.layout),
                _ => None,
            });
        }
        *writing.copies.layouts_mut() = laying.layouts.take().unwrap_or_default();
        Ok(laid)
    }
}

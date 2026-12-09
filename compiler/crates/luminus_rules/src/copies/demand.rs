//! The copies a block demanded, walked each once in a check: a copy
//! walked before answers as it did (`copies.rs`). A check walks only the
//! copies the block demanded, and writes nothing; the walk of a build,
//! which writes each copy it walks, is a step of its own once every block
//! it reads stands (`build.rs`). What both walks ask of a copy is here:
//! whether two are one, the id of one a build demands, and the frame of
//! one written.
//!
//! Once a copy's body is written, so is its frame: the layout of each
//! slot and of its result, laid out as `has_layout` lays it at the copy.
//!
//! Time: for each copy demanded, the walk of it and of the copies it
//! demands, the key of its values where they mention variables, and its
//! comparison with the copies of its member walked, or in a build
//! declared, so far; in a build, the layout of each slot,
//! once. Space: the copies walked and a work list of those waiting.

use super::held::held_constructors;
use super::writing::{Waiting, Work, Writing};
use super::{Copied, Copies, CopiesWalked, CopyFails, Crossed};
use crate::value::{Global, Mention};
use luminus_copies::{
    Callee, Crossing, Data, Layout, Owner, Prototype, PrototypeLayouts, TypeArgument,
    ValueParameter,
};
use luminus_rules_conversion::checked::ComputedArgument;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::CheckedForRules;
use luminus_rules_conversion::rules_only::ClassForRules;
use luminus_rules_conversion::rules_only::KnownForRules;
use luminus_rules_conversion::rules_only::QuestionsForRules;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_rules_use_count::layer::HoldsCountKept;
use luminus_structures::Id;
use luminus_terms::{Class, Declaration};

use crate::admission::check::Check;
use crate::value::{Environment, Instance, RigidNode, Value};
use luminus_copies::Node;
use luminus_rules_block_in_work::run::{Refusal, Wrong};
use luminus_rules_conversion::mentions::{Met, Walk};
use luminus_rules_conversion::rules_only::MentionsForRules;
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
        let mut stopped = Vec::new();
        let mut crossed = Vec::new();
        if demanded.is_empty() {
            return Ok(CopiesWalked { stopped, crossed });
        }
        let layout = self.layout_node()?;
        let mut copies = Copies::default();
        for (copy, member, place) in demanded {
            let copied = self.copied(layout, copy, &mut copies)?;
            crossed.extend(copied.crossed.into_iter().map(|each| (each, place)));
            if let Some((fails, _)) = copied.stopped {
                stopped.push((fails, member, place));
            }
        }
        Ok(CopiesWalked { stopped, crossed })
    }

    /// The member `layout` of the run as the walk reads it, none where
    /// the run has none, and no layout is asked.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub(super) fn layout_node(&mut self) -> Result<Option<RigidNode>, Wrong> {
        let Some(node) = self.converting().layout_member()? else {
            return Ok(None);
        };
        let layout = self.machine.member_at(&self.writer, node)?;
        Ok(self
            .converting()
            .settled_head(layout)
            .map_err(Refusal::where_nothing_waits)?
            .member_applied(self.machine.region())
            .map(|rigid| RigidNode::new(rigid.mention(), None)))
    }

    /// Walks a copy and every copy it demands, each once in a check; a
    /// copy walked before answers as it did. `layout` is the member
    /// `layout`, none where no layout is asked.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    // tidy(ends): each copy once in a check, by `walked_before`
    fn copied(
        &mut self,
        layout: Option<RigidNode>,
        copy: Copy,
        copies: &mut Copies,
    ) -> Result<Copied, Wrong> {
        let mut crossed = Vec::new();
        // What stops a function written in a body is said of the member
        // whose walk demanded it.
        let mut member = copy.mention.global().member();
        let mut work = vec![Waiting::Member(copy, None)];
        while let Some(waiting) = work.pop() {
            let copy = match waiting {
                Waiting::Member(copy, _) => copy,
                Waiting::Function(closure, type_, id) => {
                    let walked = self.walk_function(
                        (layout, None),
                        (closure, type_, id),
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
            let key = self.copy_key(&copy)?;
            if let Some(stopped) = self.walked_before((&copy, key), copies)? {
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
            let walked = self.walk_copy((layout, None), (&copy, None), &mut work, &mut crossed);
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
    pub(super) fn fails_of(
        walked: Result<Option<CopyFails>, Refusal>,
    ) -> Result<Option<CopyFails>, Wrong> {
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
        // One member, whichever reading of its block reached it.
        let (one, other) = (left.mention.global(), right.mention.global());
        if !self.machine.same_global(one, other) || left.values.len() != right.values.len() {
            return Ok(false);
        }
        if let (Some(left), Some(right)) = (left_key, right_key) {
            return Ok(left == right);
        }
        // A copy is code, which holds no level: two values one but for
        // the levels of their readings are one.
        for (left, right) in left.values.iter().zip(&right.values) {
            match (left, right) {
                (None, None) => {}
                (Some(left), Some(right)) => {
                    if !self.converting().converts_levels_aside(*left, *right)? {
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
    /// computed carries, a closure, given the type it stands at where the
    /// walk knows it: the copy declared before whose closure converts with
    /// it, or a new one, which goes on `work`.
    pub(super) fn function_written(
        &mut self,
        writing: &mut Writing,
        (closure, type_): (Value, Option<Value>),
        work: &mut Work,
    ) -> Result<Id<luminus_copies::Copy>, Wrong> {
        for index in 0..writing.functions_written().len() {
            let (declared, id) = writing.functions_written()[index];
            // Code holds no level (`same_copy`).
            if self.converting().converts_levels_aside(declared, closure)? {
                return Ok(id);
            }
        }
        let id = writing.declare_function(closure);
        work.push(Waiting::Function(closure, type_, id));
        Ok(id)
    }

    /// The member as the copies name it.
    pub(super) fn owner(&self, global: Global) -> Owner {
        Owner {
            block: self.machine.block_of(global).cloned(),
            member: global.member(),
        }
    }

    /// The declared function a copy calls, at its instance: its
    /// prototype; its keys, each binder whose argument the walk of a call
    /// computes closed (`computed_argument`); and its `Type` arguments,
    /// each binder whose type is a sort, its argument laid out in the
    /// build's layouts as a frame's types are (`laid_in_build`), with the
    /// constructor each part with no tag of the value of it the call is
    /// given holds (`held.rs`). Read at the values given where they are,
    /// as the call reads them. O(the binders, and the layout of each
    /// `Type` argument and the walk of the value given of it).
    pub(super) fn declared_callee(
        &mut self,
        (layout, writing): (Option<RigidNode>, &mut Writing),
        (mention, values): (Mention, &[Option<Value>]),
        crossing: Option<Crossing>,
    ) -> Result<Callee, Refusal> {
        let type_ = self.machine.declared_type(&self.writer, mention)?;
        let mut keys = Vec::new();
        let mut binders = Vec::new();
        let mut types = Vec::new();
        // The value of each `Type` argument the call is given, the first
        // at a binder of that type.
        let mut given_of_type: Vec<Option<Value>> = Vec::new();
        let mut function_values = Vec::new();
        let mut crossing_types = Vec::new();
        let mut result = None;
        if let Some(closure) = self.converting().settled_head(type_)?.function_type() {
            let mut telescope = self.converting().telescope_of(closure)?;
            let kind = telescope.kind();
            let mut position = 0;
            while telescope.given() < telescope.count() {
                let binder = self.converting().next_binder(&telescope)?;
                let type_ = self.converting().parameter(&telescope)?;
                if self.converting().computed_argument(kind, &binder, type_)?
                    == ComputedArgument::Closed
                {
                    keys.push(position);
                }
                let given = values.get(position as usize).copied().flatten();
                if let Some(value) = given
                    && let Some(slot) = types.iter().position(|&argument| argument == Some(type_))
                    && given_of_type[slot].is_none()
                {
                    given_of_type[slot] = Some(value);
                }
                if let Some(argument) = given
                    && self
                        .converting()
                        .settled_head(type_)?
                        .sort_parts()
                        .is_some()
                {
                    binders.push(position);
                    types.push(Some(argument));
                    given_of_type.push(None);
                }
                let crosses = crossing
                    .as_ref()
                    .is_some_and(|crossing| crossing.binders.contains(&position));
                if crosses {
                    crossing_types.push((position, type_));
                }
                if crosses
                    && self
                        .converting()
                        .settled_head(type_)?
                        .function_type()
                        .is_some()
                    && let Some(prototype) =
                        self.prototype_as_value((layout, writing), type_, &[])?
                {
                    function_values.push(ValueParameter {
                        binder: position,
                        prototype,
                    });
                }
                match given {
                    Some(value) => self.converting().give(&mut telescope, value)?,
                    None => {
                        self.converting().bind(&mut telescope)?;
                    }
                }
                position += 1;
            }
            result = Some(self.converting().result(&telescope)?);
        }
        let mut laid = self.laid_in_build(layout, writing, &[result])?;
        let result = laid.pop().flatten();
        // Each parameter of the prototype, in its order, at its layout.
        let in_prototype: Vec<Option<Value>> = crossing
            .as_ref()
            .map_or(&[][..], |crossing| &crossing.binders[..])
            .iter()
            .map(|binder| {
                crossing_types
                    .iter()
                    .find(|(position, _)| position == binder)
                    .map(|&(_, type_)| type_)
            })
            .collect();
        let parameters = self.laid_in_build(layout, writing, &in_prototype)?;
        let laid = self.laid_in_build(layout, writing, &types)?;
        let mut arguments = Vec::with_capacity(binders.len());
        for (((binder, layout), type_), given) in
            binders.into_iter().zip(laid).zip(types).zip(given_of_type)
        {
            let held = match (layout, type_, given) {
                (Some(layout), Some(type_), Some(value)) => held_constructors(
                    &mut self.typing(),
                    writing.copies.layouts(),
                    (layout, type_, value),
                )?,
                _ => Vec::new(),
            };
            arguments.push(TypeArgument {
                binder,
                layout,
                held,
            });
        }
        let owner = self.owner(mention.global());
        Ok(writing.function(
            owner,
            crossing,
            (keys, arguments, function_values, (parameters, result)),
        ))
    }

    /// A declared function called at a copy: no binder in the program as
    /// declared is erased there, and its prototype at the copy crosses.
    /// What stops the copy, and the prototype, none where the run has no
    /// layout or a part's stays stuck.
    pub(super) fn crossed_at(
        &mut self,
        layout: Option<RigidNode>,
        mention: Mention,
        values: &[Option<Value>],
        variadic: Option<u32>,
        crossed: &mut Vec<Crossed>,
    ) -> Result<(Option<CopyFails>, Option<Crossing>), Refusal> {
        let type_ = self.machine.declared_type(&self.writer, mention)?;
        let Some(closure) = self.converting().settled_head(type_)?.function_type() else {
            return Ok((None, None));
        };
        let mut given = self.converting().telescope_of(closure)?;
        let mut declared = self.converting().telescope_of(closure)?;
        for &value in values {
            if given.given() >= given.count() {
                break;
            }
            let mark = self.converting().next_binder(&given)?.mark;
            let at_copy = self.converting().parameter(&given)?;
            let as_declared = self.converting().parameter(&declared)?;
            if !matches!(mark, Some(Class::Ghost | Class::Tracked))
                && self.converting().in_program(as_declared)?
                    != Some(luminus_rules_conversion::class::Answer::No)
                && self.converting().in_program(at_copy)?
                    == Some(luminus_rules_conversion::class::Answer::No)
            {
                return Ok((Some(CopyFails::Erases), None));
            }
            match value {
                Some(value) => self.converting().give(&mut given, value)?,
                None => {
                    self.converting().bind(&mut given)?;
                }
            }
            self.converting().bind(&mut declared)?;
        }
        let Some(call) = layout else {
            return Ok((None, None));
        };
        let layout = self.machine.member_at(&self.writer, call)?;
        let crossing = self.crossing(layout, type_, variadic, Some(values))?;
        let global = mention.global();
        crossed.push(Crossed {
            block: self.machine.block_of(global).cloned(),
            member: global.member(),
            prototype: crossing.as_ref().map(|crossing| crossing.prototype.clone()),
        });
        Ok((None, crossing))
    }

    /// The C prototype of a function used as a value, of its type at the
    /// values given: every function used as a value follows the C
    /// convention of the target, the C function pointer of its binders in
    /// the program and its result (`language/compilation.md`, Values,
    /// Declared functions), read as a declared function's is
    /// (`crossing`). Beside it, the layout in the build of each of its
    /// parameters and of its result, the shape of each value the program
    /// holds, which the C type does not tell. None where a part's layout
    /// stays stuck. O(the binders, and the layout of each type laid).
    pub(super) fn prototype_as_value(
        &mut self,
        (layout, writing): (Option<RigidNode>, &mut Writing),
        type_: Value,
        values: &[Option<Value>],
    ) -> Result<Option<Id<Prototype>>, Refusal> {
        let Some(call) = layout else {
            return Ok(None);
        };
        let member = self.machine.member_at(&self.writer, call)?;
        let Some(crossing) = self.crossing(member, type_, None, Some(values))? else {
            return Ok(None);
        };
        let Some(closure) = self.converting().settled_head(type_)?.function_type() else {
            return Ok(None);
        };
        let mut telescope = self.converting().telescope_of(closure)?;
        let mut types = Vec::with_capacity(crossing.binders.len() + 1);
        let mut position = 0;
        while telescope.given() < telescope.count() {
            if crossing.binders.contains(&position) {
                types.push(Some(self.converting().parameter(&telescope)?));
            }
            match values.get(position as usize).copied().flatten() {
                Some(value) => self.converting().give(&mut telescope, value)?,
                None => {
                    self.converting().bind(&mut telescope)?;
                }
            }
            position += 1;
        }
        let result = crossing.prototype.result().is_some();
        if result {
            types.push(Some(self.converting().result(&telescope)?));
        }
        let mut parameters = self.laid_in_build(layout, writing, &types)?;
        let result = if result {
            parameters.pop().flatten()
        } else {
            None
        };
        let layouts = PrototypeLayouts { parameters, result };
        Ok(Some(writing.prototype(crossing.prototype, layouts)))
    }

    /// A copy used as a value, of the type given at its values: its C
    /// prototype, read the first time it is so used.
    pub(super) fn copy_as_value(
        &mut self,
        (layout, writing): (Option<RigidNode>, &mut Writing),
        copy: Id<luminus_copies::Copy>,
        (type_, values): (Value, &[Option<Value>]),
    ) -> Result<(), Refusal> {
        if writing.copies.copy(copy).prototype().is_some() {
            return Ok(());
        }
        if let Some(prototype) = self.prototype_as_value((layout, writing), type_, values)? {
            writing.copies.write_prototype(copy, prototype);
        }
        Ok(())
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
        let given = super::given_back::given_back(&writing.copies, body, parameters);
        writing.copies.write_given_back(copy, &given);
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

    /// The layout of the record whose field the address `at` names,
    /// as its type says it: `Pointer` of the cell, whose frame is that
    /// record (`cell_record`), at its first byte where the cell is
    /// `Unaligned` of it or a some-type of it, whose binders left out are
    /// ghosts. Where the type stays stuck, the address of the field has
    /// no offset: LUS6002 (`compilation.md`, Layout).
    pub(super) fn field_record(
        &mut self,
        layout: Option<RigidNode>,
        writing: &mut Writing,
        (instance, address, environment): (Instance, Term, Environment),
    ) -> Result<Result<Id<Layout>, CopyFails>, Refusal> {
        let address = self
            .machine
            .evaluate(&self.writer, instance, address, environment)?;
        let record = match self.typing().type_of_value(address)? {
            Some(type_) => match self.typing().pointed(type_)? {
                Some(cell) => self.typing().cell_record(cell)?,
                None => None,
            },
            None => None,
        };
        let laid = self
            .laid_in_build(layout, writing, &[record])?
            .first()
            .copied()
            .flatten();
        Ok(laid.ok_or(CopyFails::NoLayout(record.unwrap_or(address))))
    }
}

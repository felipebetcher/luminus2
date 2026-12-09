//! The walk of one copy (`copies.rs`): its binders and its result each
//! with a layout where they run, then each part that runs, from a stack
//! of parts: a call, a function written in a body, a declared function
//! crossed. An unknown of the block in work is its solution. A build
//! writes each part at the node it carries (`writing.rs`): a variable at
//! its slot, a value the checker computed as its value form (an array as
//! its items; a member alone that is a data symbol as its
//! address; a field of what a declared function gives as that field of
//! the call), a tuple and
//! a field, a function written in a body, the primitives of memory, a
//! call of a copy, of a declared function or of a function value with one
//! node for each binder, a value of a constructor, and a call of a
//! tracked function as what runs in its arguments; and at the entry of
//! a copy or a function, what the proofs among its binders say
//! (`facts.rs`). A callee that is a
//! path, a name and the fields taken of it, runs nothing, and is walked
//! only where the call reads its value. A function written in
//! a body that a value the checker computed carries is a copy of its own
//! (`walk_function`), whose variables outside it are known.
//!
//! tidy(raw_constructor_number): the copies name a constructor by its number in its type, as
//! data that holds no term of the rules
//!
//! Time: each part that runs once, beside what evaluation, `layout` and
//! the computed parts cost. Space: one entry of the stack for each part
//! waiting.

use super::facts::{assumed_of_each, entered};
use super::fields::{arguments_of, field_types, type_through};
use super::primitives::copy_primitive;
use super::writing::{Placed, Waiting, Work, Writing};
use super::{CaseWalked, CopyFails, Crossed, Part, Sequence, Stands, Statement};
use crate::value::{ListItems, LiteralNode};
use luminus_copies::{Callee, List, Node};
use luminus_rules_block_in_work::layer::HoldsWork;
use luminus_rules_conversion::checked::{Builds, ComputedArgument};
use luminus_rules_conversion::known::InHand;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::CheckedForRules;
use luminus_rules_conversion::rules_only::KnownForRules;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_rules_conversion::weak_head::SettledHead;
use luminus_rules_typing::layer::HoldsTyping;
use luminus_rules_use_count::layer::HoldsCounting;
use luminus_rules_use_count::rules_only::CompiledForRules;
use luminus_rules_use_count::rules_only::ConstantForRules;
use luminus_structures::Id;
use luminus_terms::{Declaration, Form, Kind, Kinded, Primitive, SequenceStatement, Term};
use luminus_values::value::ValueForm;

use crate::admission::check::Check;
use crate::value::{ClosureNode, Environment, Instance, Mention, RigidNode, Value};
use luminus_rules_block_in_work::run::{Refusal, Wrong};
use luminus_rules_conversion::class::Held;
use luminus_rules_use_count::log::Given;
use luminus_rules_use_count::replay::compiled::Copy;

impl<'s> Check<'s> {
    /// The walk of one copy: what stops it, none where nothing does. The
    /// copies it demands go on `work`, and the declared functions it
    /// calls on `crossed`. In the walk of a build, which starts at
    /// `main`, every definition that runs it reaches is demanded, and the
    /// copy is written at `written`, its id.
    pub(super) fn walk_copy(
        &mut self,
        (layout, mut writing): (Option<RigidNode>, Option<&mut Writing>),
        (copy, written): (&Copy, Option<Id<luminus_copies::Copy>>),
        work: &mut Work,
        crossed: &mut Vec<Crossed>,
    ) -> Result<Option<CopyFails>, Refusal> {
        let instance = copy.mention.reading();
        // A copy of a declared function is how it crosses there.
        if let Some((_, _, variadic, _, _, _)) = self
            .machine
            .declaration(&self.writer, copy.mention.global())
            .and_then(Declaration::external)
        {
            let (fails, _) =
                self.crossed_at(layout, copy.mention, &copy.values, variadic, crossed)?;
            return Ok(fails);
        }
        let Some(body) = self.counting().runs(copy.mention)? else {
            return Ok(None);
        };
        let closure =
            self.state_mut()
                .values()
                .closure(ClosureNode::new(instance, body, Environment::EMPTY));
        // The binders, each at the copy and as declared, where its class
        // may differ.
        let mut telescope = self.converting().telescope_of(closure)?;
        let mut declared = self.converting().telescope_of(closure)?;
        // The declared type, given what the body's binders are given: its
        // result at the copy.
        let stated = self.machine.declared_type(&self.writer, copy.mention)?;
        let Some(stated) = self.converting().settled_head(stated)?.function_type() else {
            return Err(Wrong::malformed().into());
        };
        let mut signature = self.converting().telescope_of(stated)?;
        let mut erased = Vec::new();
        if let Some(writing) = writing.as_deref_mut() {
            writing.begin_copy(false);
        }
        // Where each binder is in the copy's frame, for a build, and the
        // type of each erased, which may be a proof.
        let mut placed = Vec::with_capacity(copy.values.len());
        let mut proofs = Vec::new();
        for value in &copy.values {
            let binder = self.converting().next_binder(&telescope)?;
            let type_ = self.converting().parameter(&telescope)?;
            match value {
                Some(value) => {
                    self.converting().give(&mut telescope, *value)?;
                    self.converting().give(&mut signature, *value)?;
                    self.converting().bind(&mut declared)?;
                    placed.push(Placed::Known(Some(type_)));
                }
                None => {
                    let held = self.converting().held(binder.mark, type_, Held::Linear)?;
                    let as_declared = self.converting().parameter(&declared)?;
                    let was = self
                        .converting()
                        .held(binder.mark, as_declared, Held::Linear)?;
                    let local = self.state_mut().values().local(type_);
                    self.converting().give(&mut telescope, local)?;
                    self.converting().give(&mut signature, local)?;
                    self.converting().bind(&mut declared)?;
                    match held {
                        Held::Ghost | Held::Tracked => {
                            if matches!(was, Held::Linear | Held::Free) {
                                erased.push(local);
                            }
                            placed.push(Placed::Erased);
                            proofs.push(type_);
                        }
                        Held::Linear | Held::Free => {
                            if let Some(fails) = self.laid_out(layout, type_)? {
                                return Ok(Some(fails));
                            }
                            placed.push(match writing.as_deref_mut() {
                                Some(writing) => {
                                    let slot = Placed::Slot(writing.slot(type_));
                                    writing.binder_is(local, slot);
                                    slot
                                }
                                None => Placed::Erased,
                            });
                        }
                    }
                }
            }
        }
        // The result, which the copy gives back, has a layout where it is
        // in the program at the copy.
        let result = self.converting().result(&signature)?;
        let held = self.converting().held(None, result, Held::Linear)?;
        if matches!(held, Held::Linear | Held::Free)
            && let Some(fails) = self.laid_out(layout, result)?
        {
            return Ok(Some(fails));
        }
        let Some((_, _, inside)) = self.machine.form(&self.writer, instance, body).function()
        else {
            return Err(Wrong::malformed().into());
        };
        let environment = luminus_rules_conversion::layer::Converting::inside(&telescope);
        let mut body = None;
        let mut fills = None;
        if let Some(writing) = writing.as_deref_mut() {
            if let Some(frame) = environment.frame() {
                for (position, placed) in placed.into_iter().enumerate() {
                    writing.place(frame, position as u32, placed);
                }
            }
            // What calls a symbol from outside proves nothing.
            let symbol = written.is_some_and(|written| writing.is_symbol(written));
            let entry = match symbol {
                true => Vec::new(),
                false => assumed_of_each(&mut self.typing(), writing, &proofs)?,
            };
            let (whole, inside) = entered(writing, entry);
            body = Some(whole);
            fills = Some(inside);
        }
        let parameters = writing.as_deref().map_or(0, Writing::slots);
        let parts = vec![Part {
            term: inside,
            environment,
            stands: Stands {
                type_: Some(result),
                held,
            },
            fills,
        }];
        if let Some(fails) = self.walk_parts(
            (layout, writing.as_deref_mut()),
            instance,
            &erased,
            parts,
            (work, crossed),
        )? {
            return Ok(Some(fails));
        }
        if let (Some(writing), Some(written), Some(body)) = (writing, written, body) {
            let result = matches!(held, Held::Linear | Held::Free).then_some(result);
            self.write_copy_body(layout, writing, (written, parameters, body), result)?;
        }
        Ok(None)
    }

    /// Walks each part of a copy from the stack until none is left,
    /// finishing each sequence written once its parts are.
    fn walk_parts(
        &mut self,
        (layout, mut writing): (Option<RigidNode>, Option<&mut Writing>),
        instance: Instance,
        erased: &[crate::value::Local],
        mut parts: Vec<Part>,
        (work, crossed): (&mut Work, &mut Vec<Crossed>),
    ) -> Result<Option<CopyFails>, Refusal> {
        loop {
            if let Some(writing) = writing.as_deref_mut() {
                writing.finish(parts.len());
            }
            let Some(part) = parts.pop() else {
                return Ok(None);
            };
            if let Some(fails) = self.walk_part(
                (layout, writing.as_deref_mut()),
                instance,
                part,
                erased,
                &mut parts,
                work,
                crossed,
            )? {
                return Ok(Some(fails));
            }
        }
    }

    /// The walk of a function written in a body that a value the checker
    /// computed carries: its binders, as a function written in a body has
    /// them, and its body, in the environment of its closure, whose values
    /// the checker computed. A build writes it as the copy `id`.
    pub(super) fn walk_function(
        &mut self,
        (layout, mut writing): (Option<RigidNode>, Option<&mut Writing>),
        (closure, type_, id): (Value, Option<Value>, Id<luminus_copies::Copy>),
        work: &mut Work,
        crossed: &mut Vec<Crossed>,
    ) -> Result<Option<CopyFails>, Refusal> {
        let form = self
            .converting()
            .weak_head(closure)?
            .as_it_stands_or_fault()?;
        let Some(handle) = form.function() else {
            return Err(Wrong::malformed().into());
        };
        let node = self.machine.region()[handle];
        if let Some(writing) = writing.as_deref_mut() {
            writing.begin_copy(true);
        }
        let mut parts = Vec::new();
        // It stands at the type the walk found it at, where it knows it.
        let part = Part {
            term: node.term(),
            environment: node.environment(),
            stands: Stands {
                type_,
                held: Held::Linear,
            },
            fills: None,
        };
        let (fails, function, result) = self.copy_lambda(
            (layout, writing.as_deref_mut(), None),
            node.instance(),
            part,
            &mut parts,
        )?;
        if fails.is_some() {
            return Ok(fails);
        }
        let parameters = writing.as_deref().map_or(0, Writing::slots);
        if let Some(fails) = self.walk_parts(
            (layout, writing.as_deref_mut()),
            node.instance(),
            &[],
            parts,
            (work, crossed),
        )? {
            return Ok(Some(fails));
        }
        if let (Some(writing), Some((_, body))) = (writing, function) {
            self.write_copy_body(layout, writing, (id, parameters, body), result)?;
        }
        Ok(None)
    }

    /// A function written in a body: its binders, each laid out where it
    /// is in the program, and its body pushed on `parts`. Where it stands
    /// at a function type, its body stands at the result of that type at
    /// its binders, which has a layout where it is in the program
    /// (`language/compilation.md`, Layout: the result of a function that
    /// runs); its form writes no result type of its own. For a build: the
    /// list of its binders and the node of its body, with the type of its
    /// result where it is in the program.
    #[allow(clippy::type_complexity)]
    fn copy_lambda(
        &mut self,
        (layout, mut writing, fills): (Option<RigidNode>, Option<&mut Writing>, Option<Id<Node>>),
        instance: Instance,
        part: Part,
        parts: &mut Vec<Part>,
    ) -> Result<(Option<CopyFails>, Option<(List, Id<Node>)>, Option<Value>), Refusal> {
        let closure = self.state_mut().values().closure(ClosureNode::new(
            instance,
            part.term,
            part.environment,
        ));
        let mut telescope = self.converting().telescope_of(closure)?;
        let mut signature = match part.stands.type_ {
            Some(type_) => match self.converting().settled_head(type_)?.function_type() {
                Some(stated) => Some(self.converting().telescope_of(stated)?),
                None => None,
            },
            None => None,
        };
        // A function that is no join point's is code of its own, which
        // reads its own slots alone, until its body is walked.
        if let Some(writing) = writing.as_deref_mut()
            && !fills.is_some_and(|node| writing.in_frame(node))
        {
            writing.enter_code(parts.len());
        }
        let mut placed = Vec::new();
        // The variable each binder is, where it is one in the type the
        // function stands at too, and the type of each such erased.
        let mut locals = Vec::new();
        let mut proofs = Vec::new();
        while telescope.given() < telescope.count() {
            let mark = self.converting().next_binder(&telescope)?.mark;
            let type_ = self.converting().parameter(&telescope)?;
            let held = self.converting().held(mark, type_, Held::Linear)?;
            if matches!(held, Held::Linear | Held::Free)
                && let Some(fails) = self.laid_out(layout, type_)?
            {
                return Ok((Some(fails), None, None));
            }
            if let Some(writing) = writing.as_deref_mut() {
                placed.push(writing.held(held, type_));
            }
            // Each binder is one variable in the function and in the type
            // it stands at.
            match signature.as_mut() {
                Some(stated) if stated.given() < stated.count() => {
                    let local = self.state_mut().values().local(type_);
                    self.converting().give(&mut telescope, local)?;
                    self.converting().give(stated, local)?;
                    locals.push(local);
                    if matches!(held, Held::Ghost | Held::Tracked) {
                        proofs.push(type_);
                    }
                }
                _ => {
                    signature = None;
                    self.converting().bind(&mut telescope)?;
                }
            }
        }
        let mut stands = Stands::UNTYPED;
        let mut result = None;
        if let Some(stated) = signature
            && stated.given() == stated.count()
        {
            let type_ = self.converting().result(&stated)?;
            let held = self.converting().held(None, type_, Held::Linear)?;
            if matches!(held, Held::Linear | Held::Free) {
                if let Some(fails) = self.laid_out(layout, type_)? {
                    return Ok((Some(fails), None, None));
                }
                result = Some(type_);
            }
            stands = Stands {
                type_: Some(type_),
                held,
            };
        }
        let Some((_, _, body)) = self
            .machine
            .form(&self.writer, instance, part.term)
            .function()
        else {
            return Err(Wrong::malformed().into());
        };
        let environment = luminus_rules_conversion::layer::Converting::inside(&telescope);
        let mut written = None;
        let mut filled = None;
        if let Some(writing) = writing {
            let mut nodes = Vec::with_capacity(placed.len());
            for (position, &placed) in placed.iter().enumerate() {
                if let Some(frame) = environment.frame() {
                    writing.place(frame, position as u32, placed);
                }
                nodes.push(writing.binder_node(placed));
            }
            let parameters = writing.copies.list(&nodes);
            // A binder that is no variable of the type the function stands
            // at names nothing a fact may name.
            let proofs = match locals.len() == placed.len() {
                true => {
                    for (&local, &placed) in locals.iter().zip(&placed) {
                        writing.binder_is(local, placed);
                    }
                    assumed_of_each(&mut self.typing(), writing, &proofs)?
                }
                false => Vec::new(),
            };
            let (body, inside) = entered(writing, proofs);
            if let Some(node) = fills {
                // Every function used as a value follows the C convention
                // of the target (`language/compilation.md`, Values).
                let prototype = match part.stands.type_ {
                    Some(type_) => self.prototype_as_value((layout, writing), type_, &[])?,
                    None => None,
                };
                writing.copies.write(
                    node,
                    Node::Function {
                        parameters,
                        body,
                        prototype,
                    },
                );
            }
            written = Some((parameters, body));
            filled = Some(inside);
        }
        parts.push(Part {
            term: body,
            environment,
            stands,
            fills: filled,
        });
        Ok((None, written, result))
    }

    /// One part that runs: what it owes, and its parts that run pushed on
    /// `parts`.
    #[allow(clippy::too_many_arguments)]
    fn walk_part(
        &mut self,
        (layout, mut writing): (Option<RigidNode>, Option<&mut Writing>),
        instance: Instance,
        part: Part,
        erased: &[crate::value::Local],
        parts: &mut Vec<Part>,
        work: &mut Work,
        crossed: &mut Vec<Crossed>,
    ) -> Result<Option<CopyFails>, Refusal> {
        self.state_mut().step()?;
        let Part {
            term,
            environment,
            stands,
            fills,
        } = part;
        let at = |term| Part {
            term,
            environment,
            stands: Stands::UNTYPED,
            fills: None,
        };
        match self.machine.form(&self.writer, instance, term) {
            // A definition named as a value runs where the value is
            // called: a build demands it as a call of it would.
            // A build writes it as the code of its copy, and a definition
            // that is no code as the value the checker computed.
            Form::Mention(..) => {
                if let Some(writing) = writing {
                    let named = self
                        .machine
                        .evaluate(&self.writer, instance, term, environment)?;
                    match self.counting().demanded(named, &[], true)? {
                        Some(copy) => {
                            let definition = self
                                .machine
                                .declaration(&self.writer, copy.mention.global())
                                .and_then(Declaration::definition)
                                .is_some();
                            let named = (copy.mention, copy.values.clone());
                            let id = self.copy_written(writing, copy, work)?;
                            if let (Some(node), true) = (fills, definition) {
                                let (mention, values) = named;
                                let type_ = self.machine.declared_type(&self.writer, mention)?;
                                self.copy_as_value((layout, writing), id, (type_, &values))?;
                                writing.copies.write(node, Node::Code(Callee::Copy(id)));
                            }
                        }
                        None => {
                            if let Some(node) = fills {
                                self.write_value(
                                    (layout, writing, work, crossed),
                                    (named, stands.type_),
                                    node,
                                )?;
                            }
                        }
                    }
                }
            }
            Form::Variable(index) => {
                if let (Some(writing), Some(node)) = (writing, fills) {
                    let (frame, position) = self.machine.place_of(environment, index)?;
                    let placed = writing.placed(frame, position).or(writing.outside());
                    match (stands.held, placed) {
                        (Held::Ghost | Held::Tracked, _) | (_, Some(Placed::Erased)) => {
                            writing.copies.write(node, Node::Erased);
                        }
                        (_, Some(Placed::Slot(slot))) => {
                            writing.copies.write(node, Node::Local(slot));
                        }
                        // A join point named as a value is only called.
                        (_, Some(Placed::Join(_))) => {}
                        (_, Some(Placed::Known(_))) => {
                            let value =
                                self.machine
                                    .evaluate(&self.writer, instance, term, environment)?;
                            self.write_value(
                                (layout, writing, work, crossed),
                                (value, stands.type_),
                                node,
                            )?;
                        }
                        (Held::Linear | Held::Free, None) => {}
                    }
                }
            }
            // A literal is the value the checker reads it as.
            Form::Number { .. } | Form::Offset { .. } | Form::List { .. } => {
                if let (Some(writing), Some(node)) = (writing, fills) {
                    let value = self
                        .machine
                        .evaluate(&self.writer, instance, term, environment)?;
                    self.write_value(
                        (layout, writing, work, crossed),
                        (value, stands.type_),
                        node,
                    )?;
                }
            }
            // A type and a proof are not in the program.
            Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::TupleType { .. }
            | Form::Decided { .. }
            | Form::Ap { .. } => {
                if let (Some(writing), Some(node)) = (writing, fills) {
                    writing.copies.write(node, Node::Erased);
                }
            }
            // An unknown of the block in work stands for its solution, the
            // term the check wrote there, read outside the names it is
            // under. A block that stood holds none.
            Form::Unknown { unknown, under } => {
                let Some(solution) = luminus_terms::Read::solution(&*self.writer, unknown) else {
                    return Err(Wrong::malformed().into());
                };
                parts.push(Part {
                    term: solution,
                    environment: self.machine.outside(environment, under)?,
                    stands,
                    fills,
                });
            }
            Form::Function { kind, .. } => {
                // A lambda that runs is code; any other is not.
                if kind == Kinded::Is(Kind::Runs) {
                    let lambda = (layout, writing, fills);
                    return Ok(self.copy_lambda(lambda, instance, part, parts)?.0);
                }
                if let (Some(writing), Some(node)) = (writing, fills) {
                    writing.copies.write(node, Node::Erased);
                }
            }
            Form::Tuple { fields } => {
                let fields: Vec<Term> = fields.iter().collect();
                let writes = writing.zip(fills);
                self.copy_tuple((instance, environment, stands), &fields, parts, writes)?;
            }
            Form::Projection { value, field } => {
                let mut subject = at(value.term());
                // A field not in the program: what runs in what it is
                // taken from.
                if let (Some(writing), Some(node)) = (writing, fills) {
                    let value = writing.copies.reserve();
                    match stands.held {
                        Held::Ghost | Held::Tracked => {
                            writing.erased_after(parts.len(), node, &[value]);
                        }
                        Held::Linear | Held::Free => {
                            writing.copies.write(node, Node::Field { value, field });
                        }
                    }
                    subject.fills = Some(value);
                }
                parts.push(subject);
            }
            Form::Primitive { primitive, .. } => {
                let primitive = primitive.owned();
                let cell = match (&primitive, writing.as_deref_mut()) {
                    (Primitive::FieldAddress { address, .. }, Some(writing)) => {
                        let at = (instance, address.term(), environment);
                        self.field_record(layout, writing, at)?
                    }
                    _ => None,
                };
                let writes = writing.zip(fills);
                copy_primitive(
                    &mut self.converting(),
                    (instance, environment, term),
                    primitive,
                    parts,
                    writes,
                    cell,
                )?;
            }
            // A value seen at another type is that value.
            Form::Cast { value, .. } => parts.push(Part { fills, ..at(value) }),
            Form::Application {
                function,
                arguments,
            } => {
                let arguments: Vec<Term> = arguments.iter().collect();
                return self.copy_call(
                    (layout, writing, fills),
                    (instance, environment, stands),
                    function.term(),
                    &arguments,
                    parts,
                    work,
                    crossed,
                );
            }
            Form::Sequence { statements, result } => {
                let mut others_of = Vec::new();
                let read: Vec<Statement> = statements
                    .iter()
                    .map(|statement| match statement {
                        SequenceStatement::Bind {
                            type_,
                            mark,
                            constant,
                            value,
                            ..
                        } => Statement::Bind {
                            type_,
                            mark,
                            constant,
                            value,
                        },
                        SequenceStatement::Open { value, names } => Statement::Open {
                            value: value.term(),
                            names: names.len() as u32,
                        },
                        SequenceStatement::Case(take) => {
                            others_of.push((take.branches.iter().collect(), take.default));
                            Statement::Case {
                                scrutinee: take.scrutinee.term(),
                                rest: (
                                    take.rest.constructor,
                                    take.rest.names.len() as u32,
                                    take.rest.hypotheses.len() as u32,
                                ),
                            }
                        }
                        SequenceStatement::Join {
                            type_, value, ends, ..
                        } => Statement::Join {
                            type_,
                            value,
                            rest: match ends {
                                luminus_terms::Ends::Rest(names) => Some(names.len() as u32),
                                luminus_terms::Ends::Order(_) | luminus_terms::Ends::Unbounded => {
                                    None
                                }
                            },
                        },
                    })
                    .collect();
                let slots = statements.slots();
                let sequence = Sequence {
                    statements: &read,
                    others: &others_of,
                    slots,
                    result,
                };
                return self.copy_sequence(
                    (layout, writing.zip(fills)),
                    (instance, environment, stands),
                    &sequence,
                    erased,
                    parts,
                );
            }
            Form::Match(case) => {
                let case = luminus_terms::CaseAt::Match(case);
                let arms: Vec<_> = case.own().collect();
                let walked = self.copy_case(
                    (writing, fills),
                    (instance, environment, stands),
                    (case.scrutinee().term(), &arms, case.default()),
                    None,
                    erased,
                    parts,
                )?;
                return Ok(match walked {
                    CaseWalked::Ends(fails, _) => fails,
                    CaseWalked::Past(..) => None,
                });
            }
        }
        Ok(None)
    }

    /// A tuple that runs: each field the count's rule does not erase is
    /// walked, held inside the tuple as `stands` says the tuple is held. A
    /// field held `ghost` in a tuple in the program is erased, as an
    /// argument for a binder held `ghost` is (`language/theory.md`,
    /// Counting). Where the walk does not know the tuple's type, every
    /// field is walked. A build writes it with one node for each field,
    /// erased where the field is.
    fn copy_tuple(
        &mut self,
        (instance, environment, stands): (Instance, Environment, Stands),
        fields: &[Term],
        parts: &mut Vec<Part>,
        mut writes: Option<(&mut Writing, Id<Node>)>,
    ) -> Result<(), Refusal> {
        let length = parts.len();
        let mut nodes = Vec::with_capacity(fields.len());
        let mut walked = |term, stands, writes: &mut Option<(&mut Writing, Id<Node>)>| {
            let fills = writes.as_mut().map(|(writing, _)| writing.copies.reserve());
            parts.push(Part {
                term,
                environment,
                stands,
                fills,
            });
            fills
        };
        let telescope = match stands.type_ {
            Some(type_) => match self.converting().settled_head(type_)?.head() {
                SettledHead::TupleType(closure) => Some(self.converting().telescope_of(closure)?),
                // A proof of an equality that stands for a tuple of them.
                SettledHead::Sort(..)
                | SettledHead::FunctionType(_)
                | SettledHead::Function(_)
                | SettledHead::Rigid(_)
                | SettledHead::Constructed(_)
                | SettledHead::Tuple(_)
                | SettledHead::Local(_)
                | SettledHead::Neutral(_)
                | SettledHead::Over(_)
                | SettledHead::Literal(_) => None,
            },
            None => None,
        };
        let Some(mut telescope) = telescope else {
            for &field in fields {
                nodes.extend(walked(field, Stands::UNTYPED, &mut writes));
            }
            if let Some((writing, node)) = writes {
                Self::write_tuple(writing, (length, node), stands, &nodes);
            }
            return Ok(());
        };
        for &field in fields {
            if telescope.given() >= telescope.count() {
                return Err(Wrong::malformed().into());
            }
            let mark = self.converting().next_binder(&telescope)?.mark;
            let type_ = self.converting().parameter(&telescope)?;
            if let Some(held) =
                self.counting()
                    .held_where_given(stands.held, type_, mark, Given::field())?
            {
                let type_ = Some(type_);
                nodes.extend(walked(field, Stands { type_, held }, &mut writes));
            } else if let Some((writing, _)) = writes.as_mut() {
                nodes.push(writing.copies.node(Node::Erased));
            }
            let value = self
                .machine
                .argument(&self.writer, instance, field, environment)?;
            self.converting().give(&mut telescope, value)?;
        }
        if let Some((writing, node)) = writes {
            Self::write_tuple(writing, (length, node), stands, &nodes);
        }
        Ok(())
    }

    /// A tuple written, given the node of each field: in the program, a
    /// tuple; held where it is not, what runs in its fields.
    fn write_tuple(
        writing: &mut Writing,
        (length, node): (usize, Id<Node>),
        stands: Stands,
        fields: &[Id<Node>],
    ) {
        match stands.held {
            Held::Linear | Held::Free => {
                let fields = writing.copies.list(fields);
                writing.copies.write(node, Node::Tuple(fields));
            }
            Held::Ghost | Held::Tracked => writing.erased_after(length, node, fields),
        }
    }

    /// A call that runs: each argument of an instance binder computes,
    /// each argument the count's rule does not erase is walked, a
    /// definition with instance binders is a copy demanded, a declared
    /// function crosses, and a call of a function the checker runs
    /// computes. A call of a tracked function is no code, and what it is
    /// given stands where it is held `tracked`: code runs there. A call
    /// that builds a value, standing where `stands` says, holds its
    /// fields inside that value.
    ///
    /// A build writes at `fills` a call of a copy or of a declared
    /// function given one node for each binder: an argument erased, or
    /// given to a key of a copy, which the copy holds, is erased; a key
    /// of a declared function is the value the checker computed. A call
    /// of a tracked function is what runs in its arguments, and a call of
    /// a function the checker runs is its value.
    #[allow(clippy::too_many_arguments, clippy::too_many_lines)]
    // tidy(decides type_of_waiting): the type of a callee, for the telescope of its call
    fn copy_call(
        &mut self,
        (layout, mut writing, fills): (Option<RigidNode>, Option<&mut Writing>, Option<Id<Node>>),
        (instance, environment, stands): (Instance, Environment, Stands),
        function: Term,
        arguments: &[Term],
        parts: &mut Vec<Part>,
        work: &mut Work,
        crossed: &mut Vec<Crossed>,
    ) -> Result<Option<CopyFails>, Refusal> {
        let length = parts.len();
        let at = |term| Part {
            term,
            environment,
            stands: Stands::UNTYPED,
            fills: None,
        };
        // The node of a callee that is no path, a name and the fields taken
        // of it: what runs in it is walked. A path runs nothing, and is
        // walked only where a build calls the value it reads
        // (`call_of_value`).
        let mut callee_node = None;
        let mut base = function;
        let path = loop {
            let form = self.machine.form(&self.writer, instance, base);
            if let Some((value, _)) = form.projection() {
                base = value.term();
            } else {
                break form.mention().is_some() || form.variable().is_some();
            }
        };
        if !path {
            callee_node = writing
                .as_deref_mut()
                .map(|writing| writing.copies.reserve());
            parts.push(Part {
                fills: callee_node,
                ..at(function)
            });
        }
        let head = self
            .machine
            .evaluate(&self.writer, instance, function, environment)?;
        let mut values = Vec::with_capacity(arguments.len());
        for &argument in arguments {
            values.push({
                self.machine
                    .argument(&self.writer, instance, argument, environment)
            }?);
        }
        let named = self.counting().definition_named(head)?;
        // As it stands: a head that is no function is read by its type
        // below.
        let weak = self.converting().weak_head(head)?.as_it_stands_or_fault()?;
        let mention = named.or(weak
            .application(self.machine.region())
            .map(|node| node.mention()));
        // The type of a callee that is no function written in a body, by
        // which a call through its value crosses.
        let mut callee_type = None;
        let telescope = match weak {
            ValueForm::Function(closure) => Some(self.converting().telescope_of(closure)?),
            other @ (ValueForm::Sort(..)
            | ValueForm::FunctionType(_)
            | ValueForm::Rigid(_)
            | ValueForm::Constructed(_)
            | ValueForm::TupleType(_)
            | ValueForm::Tuple(_)
            | ValueForm::Local(_)
            | ValueForm::Unknown(_)
            | ValueForm::Neutral(_)
            | ValueForm::Suspended(_)
            | ValueForm::Over(_)
            | ValueForm::Literal(_)) => {
                let type_ = match mention {
                    Some(mention) => Some(self.machine.declared_type(&self.writer, mention)?),
                    None => self.converting().type_of_waiting(Value::from(other))?,
                };
                callee_type = type_;
                match type_ {
                    Some(type_) => match self.converting().telescope(type_) {
                        Ok(telescope) => Some(telescope),
                        Err(Refusal::Wrong(Wrong::Bound(budget))) => {
                            return Err(Wrong::Bound(budget).into());
                        }
                        Err(_) => None,
                    },
                    None => None,
                }
            }
        };
        // A callee whose binders are not known: what it is given is walked
        // as code, and nothing is asked of it.
        let Some(mut telescope) = telescope else {
            parts.extend(arguments.iter().copied().map(at));
            return Ok(None);
        };
        let kind = telescope.kind();
        // A callee that is not called in the program is no code: a call
        // the checker runs, an erased one, and a tracked one.
        if !path && matches!(kind, Some(Kind::Checked | Kind::Erased | Kind::Tracked)) {
            parts.truncate(length);
        }
        match kind {
            Some(Kind::Runs | Kind::Tracked) | None => {}
            // A call of a function the checker runs is a constant.
            Some(Kind::Checked) => {
                let arguments = self.state_mut().run_of(&values);
                let call = {
                    self.machine.eliminate_value(
                        &self.writer,
                        head,
                        crate::value::Elimination::Apply(arguments),
                    )
                }?;
                if let Some(stuck) = self.counting().stuck_at(call, None)? {
                    return Ok(Some(CopyFails::Stuck(stuck)));
                }
                if let (Some(writing), Some(node)) = (writing, fills) {
                    self.write_value((layout, writing, work, crossed), (call, stands.type_), node)?;
                }
                return Ok(None);
            }
            // A call of an erased function is no code, nor what it is
            // given.
            Some(Kind::Erased) => {
                if let (Some(writing), Some(node)) = (writing, fills) {
                    writing.copies.write(node, Node::Erased);
                }
                return Ok(None);
            }
        }
        let tracked = kind == Some(Kind::Tracked);
        let declaration =
            mention.and_then(|mention| self.machine.declaration(&self.writer, mention.global()));
        // A key of a declared function is in the call; a key of a copy,
        // in the copy.
        let external = declaration.and_then(Declaration::external).is_some();
        // A parameter of the former of a constructor is given where
        // nothing runs, as the rule of the call gives it.
        let builds = match mention {
            Some(mention) => self.converting().builds(mention.global())?,
            None => None,
        };
        let (parameters, to) = match builds {
            Some(Builds::Constructor { parameters }) => (parameters, Given::built()),
            Some(Builds::Former) => (0, Given::built()),
            None if tracked => (0, Given::tracked_binder()),
            None => (0, Given::binder()),
        };
        // For a build: one node for each binder given.
        let mut nodes = Vec::with_capacity(values.len());
        for (position, &value) in values.iter().enumerate() {
            if telescope.given() >= telescope.count() {
                break;
            }
            let binder = self.converting().next_binder(&telescope)?;
            let type_ = self.converting().parameter(&telescope)?;
            let runs = position as u32 >= parameters;
            let computes = match runs {
                // What a tracked function is given that the checker
                // computes is no code, and no copy reads it.
                true if tracked => ComputedArgument::Held,
                true => self.converting().computed_argument(kind, &binder, type_)?,
                false => ComputedArgument::Held,
            };
            let stuck = match computes {
                ComputedArgument::Held => None,
                ComputedArgument::Closed => Some(self.counting().stuck_at(value, Some(type_))?),
                ComputedArgument::UpToVariables => {
                    Some(self.counting().stuck_up_to_variables(value, Some(type_))?)
                }
            };
            let node = match stuck {
                Some(Some(stuck)) => return Ok(Some(CopyFails::Stuck(stuck))),
                Some(None) => match writing.as_deref_mut() {
                    Some(writing) if external && computes == ComputedArgument::Closed => {
                        let node = writing.copies.reserve();
                        self.write_value(
                            (layout, writing, work, crossed),
                            (value, Some(type_)),
                            node,
                        )?;
                        Some(node)
                    }
                    Some(writing) => Some(writing.copies.node(Node::Erased)),
                    None => None,
                },
                None if runs => {
                    let held =
                        self.counting()
                            .held_where_given(stands.held, type_, binder.mark, to)?;
                    match (held, writing.as_deref_mut()) {
                        (Some(held), writing) => {
                            let fills = writing.map(|writing| writing.copies.reserve());
                            parts.push(Part {
                                term: arguments[position],
                                environment,
                                stands: Stands {
                                    type_: Some(type_),
                                    held,
                                },
                                fills,
                            });
                            fills
                        }
                        (None, Some(writing)) => Some(writing.copies.node(Node::Erased)),
                        (None, None) => None,
                    }
                }
                None => writing
                    .as_deref_mut()
                    .map(|writing| writing.copies.node(Node::Erased)),
            };
            nodes.extend(node);
            self.converting().give(&mut telescope, value)?;
        }
        if tracked {
            // What runs in what it is given, then nothing.
            if let (Some(writing), Some(node)) = (writing, fills) {
                writing.erased_after(length, node, &nodes);
            }
            return Ok(None);
        }
        // Each binder given, for a call written: a call given fewer, or
        // given more, is not written yet.
        let whole = telescope.given() == telescope.count() && nodes.len() == values.len();
        let Some(mention) = mention else {
            if let (Some(writing), Some(node), true) = (writing, fills, whole) {
                let closure = weak.function().map(|_| head);
                let callee = (instance, environment, function, closure);
                let given: Vec<_> = values.iter().copied().map(Some).collect();
                let called = (callee_node, &nodes[..]);
                let typed = callee_type.map(|type_| (type_, &given[..]));
                let written =
                    self.call_of_value((layout, writing), callee, called, typed, parts, work)?;
                writing.copies.write(node, written);
            }
            return Ok(None);
        };
        // A value of a constructor: its fields, after its parameters; held
        // where it is not in the program, what runs in its fields.
        if let (Some(Builds::Constructor { parameters }), Some(writing), Some(node), true) =
            (builds, writing.as_deref_mut(), fills, whole)
            && let Some((_, _, number, _)) = declaration.and_then(Declaration::constructor)
            && let Some(fields) = nodes.get(parameters as usize..)
        {
            match stands.held {
                Held::Linear | Held::Free => {
                    let fields = writing.copies.list(fields);
                    let constructor = number.raw();
                    writing.copies.write(
                        node,
                        Node::Constructed {
                            constructor,
                            fields,
                        },
                    );
                }
                Held::Ghost | Held::Tracked => writing.erased_after(length, node, fields),
            }
            return Ok(None);
        }
        match declaration {
            Some(Declaration::Definition { .. }) => {
                if let Some(copy) = self.counting().demanded(head, &values, writing.is_some())? {
                    match writing {
                        Some(writing) => {
                            let id = self.copy_written(writing, copy, work)?;
                            if let (Some(node), true) = (fills, whole && builds.is_none()) {
                                let arguments = writing.copies.list(&nodes);
                                writing.copies.write(
                                    node,
                                    Node::Call {
                                        callee: Callee::Copy(id),
                                        arguments,
                                    },
                                );
                            }
                        }
                        None => work.push(Waiting::Member(copy, None)),
                    }
                }
                Ok(None)
            }
            Some(Declaration::External { variadic, .. }) => {
                let given: Vec<_> = values.iter().copied().map(Some).collect();
                let (fails, crossing) =
                    self.crossed_at(layout, mention, &given, variadic, crossed)?;
                if fails.is_none()
                    && let (Some(writing), Some(node), true) = (writing, fills, whole)
                {
                    let callee =
                        self.declared_callee((layout, writing), (mention, &given), crossing)?;
                    let arguments = writing.copies.list(&nodes);
                    writing.copies.write(node, Node::Call { callee, arguments });
                }
                Ok(fails)
            }
            _ => Ok(None),
        }
    }

    /// A call of a function value no definition names, given what it is
    /// called with: a jump where it is a join point or a label; a call of
    /// a copy where it is a function written in a body that a value the
    /// checker computed carries; and a call of the value in a slot or
    /// that its node computes, a path walked here.
    fn call_of_value(
        &mut self,
        (layout, writing): (Option<RigidNode>, &mut Writing),
        (instance, environment, function, closure): (Instance, Environment, Term, Option<Value>),
        (callee_node, arguments): (Option<Id<Node>>, &[Id<Node>]),
        typed: Option<(Value, &[Option<Value>])>,
        parts: &mut Vec<Part>,
        work: &mut Work,
    ) -> Result<Node, Refusal> {
        // The variable the callee is read from, through its fields, the
        // innermost last.
        let mut base = function;
        let mut fields = Vec::new();
        let placed = loop {
            let form = self.machine.form(&self.writer, instance, base);
            if let Some((value, field)) = form.projection() {
                base = value.term();
                fields.push(field);
            } else if let Some(index) = form.variable() {
                let (frame, position) = self.machine.place_of(environment, index)?;
                break writing.placed(frame, position).or(writing.outside());
            } else {
                break form.mention().map(|_| Placed::Known(None));
            }
        };
        let projected = !fields.is_empty();
        enum Called {
            Jump(Id<Node>),
            Copy(Id<luminus_copies::Copy>),
            Value(Id<Node>),
        }
        let called = match (placed, closure) {
            (Some(Placed::Join(target)), _) if !projected => Called::Jump(target),
            (Some(Placed::Known(known)), Some(closure)) => {
                let value = self
                    .machine
                    .evaluate(&self.writer, instance, base, environment)?;
                let type_ = type_through(&mut self.typing(), (value, known), &fields)?;
                Called::Copy(self.function_written(writing, (closure, type_), work)?)
            }
            (Some(Placed::Slot(slot)), _) if !projected => {
                Called::Value(writing.copies.node(Node::Local(slot)))
            }
            // The value the callee reads, walked now that it is called.
            _ => Called::Value(match callee_node {
                Some(node) => node,
                None => {
                    let node = writing.copies.reserve();
                    parts.push(Part {
                        term: function,
                        environment,
                        stands: Stands::UNTYPED,
                        fills: Some(node),
                    });
                    node
                }
            }),
        };
        let (prototype, result) = match (&called, typed) {
            (Called::Value(_), Some((type_, values))) => (
                self.prototype_as_value((layout, writing), type_, values)?,
                self.result_in_build((layout, writing), type_, values)?,
            ),
            _ => (None, None),
        };
        let arguments = writing.copies.list(arguments);
        Ok(match called {
            Called::Jump(target) => Node::Jump { target, arguments },
            Called::Copy(copy) => Node::Call {
                callee: Callee::Copy(copy),
                arguments,
            },
            Called::Value(function) => Node::CallValue {
                function,
                arguments,
                prototype,
                result,
            },
        })
    }

    /// Writes a value the checker computed at `node`, as the nodes of its
    /// value form. A function value is the code of a copy, demanded as a
    /// definition named as a value is, or of a declared function; a
    /// function written in a body that the value carries is a copy of its
    /// own (`function_written`). An address in static data is the call of
    /// the declared function that gives it, at its keys, as the program
    /// would write it (`language/memory.md`, The address of a constant).
    /// A part of no other form stays unwritten. One loop over a stack of
    /// the parts waiting.
    pub(super) fn write_value(
        &mut self,
        (layout, writing, work, crossed): (
            Option<RigidNode>,
            &mut Writing,
            &mut Work,
            &mut Vec<Crossed>,
        ),
        (value, type_): (Value, Option<Value>),
        node: Id<Node>,
    ) -> Result<(), Refusal> {
        let mut waiting = vec![(value, type_, node)];
        while let Some((value, type_, node)) = waiting.pop() {
            self.state_mut().step()?;
            let form = self
                .converting()
                .weak_head(value)?
                .as_it_stands_or_fault()?;
            if (form.function().is_some() || form.rigid().is_some())
                && let Some(code) = self.code_of((layout, writing, work, crossed), value)?
            {
                writing.copies.write(node, Node::Code(code));
                continue;
            }
            let mut parts = |writing: &mut Writing, values: &[Value], types: Vec<Option<Value>>| {
                let nodes: Vec<Id<Node>> =
                    values.iter().map(|_| writing.copies.reserve()).collect();
                for ((&value, type_), &node) in values.iter().zip(types).zip(&nodes) {
                    waiting.push((value, type_, node));
                }
                writing.copies.list(&nodes)
            };
            let written = match form {
                ValueForm::Literal(literal) => match self.machine.region()[literal] {
                    LiteralNode::Natural { magnitude, .. } => {
                        let words = self.machine.region().words(magnitude).to_vec();
                        let magnitude = writing.copies.magnitude(&words);
                        Node::Number {
                            negative: false,
                            magnitude,
                        }
                    }
                    LiteralNode::Word {
                        negative,
                        magnitude,
                        ..
                    } => {
                        let words = self.machine.region().words(magnitude).to_vec();
                        let magnitude = writing.copies.magnitude(&words);
                        Node::Number {
                            negative,
                            magnitude,
                        }
                    }
                    LiteralNode::List {
                        items: ListItems::Each(items),
                        ..
                    } => {
                        let values = arguments_of(&*self, items);
                        let types = vec![None; values.len()];
                        Node::Items(parts(writing, &values, types))
                    }
                    LiteralNode::List {
                        items: ListItems::Repeated { item, count },
                        ..
                    } => {
                        let words = self.machine.region().words(count).to_vec();
                        let count = writing.copies.magnitude(&words);
                        let reserved = writing.copies.reserve();
                        waiting.push((item, None, reserved));
                        Node::Repeated {
                            item: reserved,
                            count,
                        }
                    }
                    LiteralNode::Offset { .. } => continue,
                },
                ValueForm::Tuple(tuple) => {
                    let values = arguments_of(&*self, self.machine.region()[tuple].fields());
                    let types = field_types(&mut self.typing(), type_, None, &values)?;
                    Node::Tuple(parts(writing, &values, types))
                }
                ValueForm::Constructed(_) => {
                    let constructed = Value::from(form);
                    // Where code runs a list is an array in hand, and a
                    // content the value it holds.
                    match self.converting().in_hand(constructed)? {
                        Some(InHand::Items(items)) => {
                            let types = vec![None; items.len()];
                            let items = parts(writing, &items, types);
                            writing.copies.write(node, Node::Items(items));
                            continue;
                        }
                        Some(InHand::Held(held)) => {
                            waiting.push((held, None, node));
                            continue;
                        }
                        None => {}
                    }
                    let Some((number, fields)) = self.machine.taken(&self.writer, constructed)?
                    else {
                        continue;
                    };
                    let values = arguments_of(&*self, fields);
                    let types = field_types(&mut self.typing(), type_, Some(number), &values)?;
                    Node::Constructed {
                        constructor: number.raw(),
                        fields: parts(writing, &values, types),
                    }
                }
                ValueForm::Function(_) => {
                    let id = self.function_written(writing, (value, type_), work)?;
                    if let Some(type_) = type_ {
                        self.copy_as_value((layout, writing), id, (type_, &[]))?;
                    }
                    Node::Code(Callee::Copy(id))
                }
                ValueForm::Rigid(rigid) => {
                    let rigid = self.machine.region()[rigid];
                    let Some(arguments) = rigid.arguments() else {
                        // A member alone: the address of a data symbol.
                        let Some((data, first)) = self.data_symbol(layout, writing, value)? else {
                            continue;
                        };
                        waiting.extend(first.map(|(value, node)| (value, None, node)));
                        writing.copies.write(node, Node::Data(data));
                        continue;
                    };
                    let arguments = arguments_of(&*self, arguments);
                    let Some((callee, nodes)) = self.static_address(
                        (layout, writing, crossed),
                        rigid.mention(),
                        &arguments,
                    )?
                    else {
                        continue;
                    };
                    let mut written = Vec::with_capacity(nodes.len());
                    for (argument, runs) in arguments.into_iter().zip(nodes) {
                        written.push(if runs {
                            let reserved = writing.copies.reserve();
                            waiting.push((argument, None, reserved));
                            reserved
                        } else {
                            writing.copies.node(Node::Erased)
                        });
                    }
                    let arguments = writing.copies.list(&written);
                    Node::Call { callee, arguments }
                }
                // A field of what a declared function gives, as of the
                // float a literal is: the field of the call.
                ValueForm::Neutral(neutral) => {
                    let neutral = self.machine.region()[neutral];
                    let (Some(field), Some(eliminated)) = (
                        neutral.elimination().and_then(|step| step.projection()),
                        neutral.eliminated(),
                    ) else {
                        continue;
                    };
                    let value = writing.copies.reserve();
                    waiting.push((eliminated, None, value));
                    Node::Field { value, field }
                }
                ValueForm::Sort(..)
                | ValueForm::FunctionType(_)
                | ValueForm::TupleType(_)
                | ValueForm::Local(_)
                | ValueForm::Unknown(_)
                | ValueForm::Suspended(_)
                | ValueForm::Over(_) => continue,
            };
            writing.copies.write(node, written);
        }
        Ok(())
    }

    /// The code a function value the checker computed is, where it names
    /// a definition: its copy, demanded as a definition named as a value
    /// is, or the declared function at its prototype.
    fn code_of(
        &mut self,
        (layout, writing, work, crossed): (
            Option<RigidNode>,
            &mut Writing,
            &mut Work,
            &mut Vec<Crossed>,
        ),
        value: Value,
    ) -> Result<Option<Callee>, Refusal> {
        let Some(copy) = self.counting().demanded(value, &[], true)? else {
            return Ok(None);
        };
        let global = copy.mention.global();
        match self.machine.declaration(&self.writer, global) {
            Some(Declaration::Definition { .. }) => {
                let (mention, values) = (copy.mention, copy.values.clone());
                let id = self.copy_written(writing, copy, work)?;
                let type_ = self.machine.declared_type(&self.writer, mention)?;
                self.copy_as_value((layout, writing), id, (type_, &values))?;
                Ok(Some(Callee::Copy(id)))
            }
            Some(Declaration::External { variadic, .. }) => {
                let (_, crossing) =
                    self.crossed_at(layout, copy.mention, &copy.values, variadic, crossed)?;
                let values = (copy.mention, &copy.values[..]);
                Ok(Some(self.declared_callee(
                    (layout, writing),
                    values,
                    crossing,
                )?))
            }
            _ => Ok(None),
        }
    }

    /// A declared function applied in a value the checker computed, an
    /// address in static data: the declared function at its prototype,
    /// and for each argument whether it is in the program, by the class
    /// of its binder. None for a member that is not declared so.
    fn static_address(
        &mut self,
        (layout, writing, crossed): (Option<RigidNode>, &mut Writing, &mut Vec<Crossed>),
        mention: Mention,
        arguments: &[Value],
    ) -> Result<Option<(Callee, Vec<bool>)>, Refusal> {
        let global = mention.global();
        let Some((_, _, variadic, _, _, _)) = self
            .machine
            .declaration(&self.writer, global)
            .and_then(Declaration::external)
        else {
            return Ok(None);
        };
        let type_ = self.machine.declared_type(&self.writer, mention)?;
        let Some(closure) = self.converting().settled_head(type_)?.function_type() else {
            return Ok(None);
        };
        let mut telescope = self.converting().telescope_of(closure)?;
        let kind = telescope.kind();
        let mut runs = Vec::with_capacity(arguments.len());
        for &argument in arguments {
            if telescope.given() >= telescope.count() {
                return Ok(None);
            }
            let binder = self.converting().next_binder(&telescope)?;
            let type_ = self.converting().parameter(&telescope)?;
            // A key of a declared function is in the call, as at a call
            // in the program (`copy_call`).
            runs.push(
                match self.converting().computed_argument(kind, &binder, type_)? {
                    ComputedArgument::Closed => true,
                    ComputedArgument::UpToVariables => false,
                    ComputedArgument::Held => self
                        .counting()
                        .held_where_given(Held::Linear, type_, binder.mark, Given::binder())?
                        .is_some(),
                },
            );
            self.converting().give(&mut telescope, argument)?;
        }
        let given: Vec<_> = arguments.iter().copied().map(Some).collect();
        let (_, crossing) = self.crossed_at(layout, mention, &given, variadic, crossed)?;
        let callee = self.declared_callee((layout, writing), (mention, &given), crossing)?;
        Ok(Some((callee, runs)))
    }
}

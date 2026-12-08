//! The walk of one copy (`copies.rs`): its binders and its result each
//! with a layout where they run, then each part that runs, from a stack
//! of parts: a call, a function written in a body, a declared function
//! crossed. A build writes each part at the node it carries
//! (`writing.rs`): a variable at its slot, a value the checker computed
//! as its value form, a tuple, a call of a copy or of a declared function
//! with one node for each binder, and a call of a tracked function as
//! what runs in its arguments.
//!
//! tidy(raw_constructor_number): the copies name a constructor by its number in its type, as
//! data that holds no term of the rules
//!
//! Time: each part that runs once, beside what evaluation, `layout` and
//! the computed parts cost. Space: one entry of the stack for each part
//! waiting.

use super::writing::{Placed, Work, Writing};
use super::{CaseWalked, CopyFails, Crossed, Part, Sequence, Stands, Statement};
use crate::value::{Arguments, ListItems, LiteralNode};
use luminus_copies::{Callee, Node, Prototype};
use luminus_rules_block_in_work::layer::HoldsWork;
use luminus_rules_conversion::checked::{Builds, ComputedArgument};
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::CheckedForRules;
use luminus_rules_conversion::rules_only::ClassForRules;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_rules_conversion::weak_head::SettledHead;
use luminus_rules_use_count::layer::HoldsCounting;
use luminus_rules_use_count::rules_only::CompiledForRules;
use luminus_rules_use_count::rules_only::ConstantForRules;
use luminus_structures::Id;
use luminus_terms::{Class, Declaration, Form, Kind, Kinded, Primitive, SequenceStatement, Term};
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
            writing.begin_copy();
        }
        // Where each binder is in the copy's frame, for a build.
        let mut placed = Vec::with_capacity(copy.values.len());
        for value in &copy.values {
            let binder = self.converting().next_binder(&telescope)?;
            let type_ = self.converting().parameter(&telescope)?;
            match value {
                Some(value) => {
                    self.converting().give(&mut telescope, *value)?;
                    self.converting().give(&mut signature, *value)?;
                    self.converting().bind(&mut declared)?;
                    placed.push(Placed::Known);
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
                        }
                        Held::Linear | Held::Free => {
                            if let Some(fails) = self.laid_out(layout, type_)? {
                                return Ok(Some(fails));
                            }
                            placed.push(match writing.as_deref_mut() {
                                Some(writing) => Placed::Slot(writing.slot()),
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
        if let Some(writing) = writing.as_deref_mut() {
            if let Some(frame) = environment.frame() {
                for (position, placed) in placed.into_iter().enumerate() {
                    writing.place(frame, position as u32, placed);
                }
            }
            body = Some(writing.copies.reserve());
        }
        let parameters = writing.as_deref().map_or(0, Writing::slots);
        let mut parts = vec![Part {
            term: inside,
            environment,
            stands: Stands {
                type_: Some(result),
                held,
            },
            fills: body,
        }];
        loop {
            if let Some(writing) = writing.as_deref_mut() {
                writing.finish(parts.len());
            }
            let Some(part) = parts.pop() else {
                break;
            };
            if let Some(fails) = self.walk_part(
                (layout, writing.as_deref_mut()),
                instance,
                part,
                &erased,
                &mut parts,
                work,
                crossed,
            )? {
                return Ok(Some(fails));
            }
        }
        if let (Some(writing), Some(written), Some(body)) = (writing, written, body) {
            let slots = writing.slots();
            writing
                .copies
                .write_body(written, (parameters, slots), body);
        }
        Ok(None)
    }

    /// One part that runs: what it owes, and its parts that run pushed on
    /// `parts`.
    #[allow(clippy::too_many_arguments)]
    fn walk_part(
        &mut self,
        (layout, writing): (Option<RigidNode>, Option<&mut Writing>),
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
            Form::Mention(..) => {
                if let Some(writing) = writing {
                    let named = self
                        .machine
                        .evaluate(&self.writer, instance, term, environment)?;
                    if let Some(copy) = self.counting().demanded(named, &[], true)? {
                        self.copy_written(writing, copy, work)?;
                    }
                }
            }
            Form::Variable(index) => {
                if let (Some(writing), Some(node)) = (writing, fills) {
                    let (frame, position) = self.machine.place_of(environment, index)?;
                    match (stands.held, writing.placed(frame, position)) {
                        (Held::Ghost | Held::Tracked, _) | (_, Some(Placed::Erased)) => {
                            writing.copies.write(node, Node::Erased);
                        }
                        (_, Some(Placed::Slot(slot))) => {
                            writing.copies.write(node, Node::Local(slot));
                        }
                        (_, Some(Placed::Known)) => {
                            let value =
                                self.machine
                                    .evaluate(&self.writer, instance, term, environment)?;
                            self.write_value(writing, value, node)?;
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
                    self.write_value(writing, value, node)?;
                }
            }
            Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::TupleType { .. }
            | Form::Decided { .. }
            | Form::Ap { .. }
            | Form::Unknown { .. } => {}
            Form::Function { kind, .. } => {
                // A lambda that runs is code; any other is not.
                if kind == Kinded::Is(Kind::Runs) {
                    return self.copy_lambda(layout, instance, part, parts);
                }
            }
            Form::Tuple { fields } => {
                let fields: Vec<Term> = fields.iter().collect();
                let writes = writing.zip(fills);
                self.copy_tuple((instance, environment, stands), &fields, parts, writes)?;
            }
            Form::Projection { value, .. } => {
                let mut subject = at(value.term());
                // A field not in the program: what runs in what it is
                // taken from. A field in the program is not written yet.
                if let (Some(writing), Some(node)) = (writing, fills)
                    && matches!(stands.held, Held::Ghost | Held::Tracked)
                {
                    let fills = writing.copies.reserve();
                    writing.erased_after(parts.len(), node, &[fills]);
                    subject.fills = Some(fills);
                }
                parts.push(subject);
            }
            Form::Primitive { primitive, .. } => match primitive {
                Primitive::FieldAddress { .. }
                | Primitive::Cut { .. }
                | Primitive::CutThrough { .. }
                | Primitive::Mend { .. }
                | Primitive::MendThrough { .. }
                | Primitive::Viewed { .. } => primitive.parts(|part| parts.push(at(part))),
                // The value read for its tag is erased.
                Primitive::Tag { token, .. } => parts.push(at(token.term())),
                // The values a view is at are erased.
                Primitive::View { address, .. } => parts.push(at(address.term())),
                Primitive::Array { items, .. } => parts.extend(items.iter().map(at)),
                Primitive::RepeatedArray { item, .. } => parts.push(at(item)),
                Primitive::Sized { .. } => {}
            },
            Form::Cast { value, .. } => parts.push(at(value)),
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
                    (instance, environment, stands),
                    (case.scrutinee().term(), &arms, case.default()),
                    None,
                    erased,
                    parts,
                )?;
                return Ok(match walked {
                    CaseWalked::Ends(fails) => fails,
                    CaseWalked::Past(_) => None,
                });
            }
        }
        Ok(None)
    }

    /// A function that runs written in a body: each binder that runs
    /// has a layout, and its body runs.
    fn copy_lambda(
        &mut self,
        layout: Option<RigidNode>,
        instance: Instance,
        part: Part,
        parts: &mut Vec<Part>,
    ) -> Result<Option<CopyFails>, Refusal> {
        let closure = self.state_mut().values().closure(ClosureNode::new(
            instance,
            part.term,
            part.environment,
        ));
        let mut telescope = self.converting().telescope_of(closure)?;
        while telescope.given() < telescope.count() {
            let mark = self.converting().next_binder(&telescope)?.mark;
            let type_ = self.converting().parameter(&telescope)?;
            if matches!(
                self.converting().held(mark, type_, Held::Linear)?,
                Held::Linear | Held::Free
            ) && let Some(fails) = self.laid_out(layout, type_)?
            {
                return Ok(Some(fails));
            }
            self.converting().bind(&mut telescope)?;
        }
        let Some((_, _, body)) = self
            .machine
            .form(&self.writer, instance, part.term)
            .function()
        else {
            return Err(Wrong::malformed().into());
        };
        // A function written in a body writes no result type: its body
        // stands where nothing says how its value is held.
        parts.push(Part {
            term: body,
            environment: luminus_rules_conversion::layer::Converting::inside(&telescope),
            stands: Stands::UNTYPED,
            fills: None,
        });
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
        if !match self.machine.form(&self.writer, instance, function) {
            Form::Mention(..) | Form::Variable(..) => true,
            Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::Function { .. }
            | Form::Application { .. }
            | Form::Sequence { .. }
            | Form::Match(..)
            | Form::TupleType { .. }
            | Form::Tuple { .. }
            | Form::Projection { .. }
            | Form::Primitive { .. }
            | Form::Cast { .. }
            | Form::Decided { .. }
            | Form::Ap { .. }
            | Form::Number { .. }
            | Form::Offset { .. }
            | Form::List { .. }
            | Form::Unknown { .. } => false,
        } {
            parts.push(at(function));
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
                    self.write_value(writing, call, node)?;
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
                        self.write_value(writing, value, node)?;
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
        // Each binder given, for a call written: a call given fewer, or
        // given more, is not written yet.
        let whole = telescope.given() == telescope.count() && nodes.len() == values.len();
        let Some(mention) = mention else {
            return Ok(None);
        };
        if tracked {
            // What runs in what it is given, then nothing.
            if let (Some(writing), Some(node)) = (writing, fills) {
                writing.erased_after(length, node, &nodes);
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
                        None => work.push((copy, None)),
                    }
                }
                Ok(None)
            }
            Some(Declaration::External { variadic, .. }) => {
                let given: Vec<_> = values.iter().copied().map(Some).collect();
                let (fails, prototype) =
                    self.crossed_at(layout, mention, &given, variadic, crossed)?;
                if fails.is_none()
                    && let (Some(writing), Some(node), true) = (writing, fills, whole)
                {
                    let global = mention.global();
                    let owner = self.owner(global);
                    let callee = writing.function(global, owner, prototype);
                    let arguments = writing.copies.list(&nodes);
                    writing.copies.write(node, Node::Call { callee, arguments });
                }
                Ok(fails)
            }
            _ => Ok(None),
        }
    }

    /// A declared function called at a copy: no binder in the program as
    /// declared is erased there, and its prototype at the copy crosses.
    /// What stops the copy, and the prototype, none where the run has no
    /// layout or a part's stays stuck.
    fn crossed_at(
        &mut self,
        layout: Option<RigidNode>,
        mention: Mention,
        values: &[Option<Value>],
        variadic: Option<u32>,
        crossed: &mut Vec<Crossed>,
    ) -> Result<(Option<CopyFails>, Option<Prototype>), Refusal> {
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
        let prototype = crossing.map(|crossing| crossing.prototype);
        crossed.push(Crossed {
            block: self.machine.block_of(global).cloned(),
            member: global.member(),
            prototype: prototype.clone(),
        });
        Ok((None, prototype))
    }

    /// Writes a value the checker computed at `node`, as the nodes of its
    /// value form; a part that is no number, list, tuple or value of a
    /// constructor stays unwritten. One loop over a stack of the parts
    /// waiting.
    pub(super) fn write_value(
        &mut self,
        writing: &mut Writing,
        value: Value,
        node: Id<Node>,
    ) -> Result<(), Refusal> {
        let mut waiting = vec![(value, node)];
        while let Some((value, node)) = waiting.pop() {
            self.state_mut().step()?;
            let form = self
                .converting()
                .weak_head(value)?
                .as_it_stands_or_fault()?;
            let mut parts = |writing: &mut Writing, values: &[Value]| {
                let nodes: Vec<Id<Node>> =
                    values.iter().map(|_| writing.copies.reserve()).collect();
                waiting.extend(values.iter().copied().zip(nodes.iter().copied()));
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
                        let values = self.arguments_of(items);
                        Node::Items(parts(writing, &values))
                    }
                    LiteralNode::Offset { .. }
                    | LiteralNode::List {
                        items: ListItems::Repeated { .. },
                        ..
                    } => continue,
                },
                ValueForm::Tuple(tuple) => {
                    let values = self.arguments_of(self.machine.region()[tuple].fields());
                    Node::Tuple(parts(writing, &values))
                }
                ValueForm::Constructed(_) => {
                    let Some((number, fields)) = self.machine.taken(&self.writer, value)? else {
                        continue;
                    };
                    let values = self.arguments_of(fields);
                    Node::Constructed {
                        constructor: number.raw(),
                        fields: parts(writing, &values),
                    }
                }
                ValueForm::Sort(..)
                | ValueForm::FunctionType(_)
                | ValueForm::Function(_)
                | ValueForm::Rigid(_)
                | ValueForm::TupleType(_)
                | ValueForm::Local(_)
                | ValueForm::Unknown(_)
                | ValueForm::Neutral(_)
                | ValueForm::Suspended(_)
                | ValueForm::Over(_) => continue,
            };
            writing.copies.write(node, written);
        }
        Ok(())
    }

    /// The values of a run, in order.
    fn arguments_of(&self, run: Arguments) -> Vec<Value> {
        (0..run.count())
            .filter_map(|position| self.machine.region().argument(run, position))
            .collect()
    }
}

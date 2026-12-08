//! The walk of one copy (`copies.rs`): its binders and its result each
//! with a layout where they run, then each part that runs, from a stack
//! of parts: a call, a function written in a body, a declared function
//! crossed.
//!
//! Time: each part that runs once, beside what evaluation, `layout` and
//! the computed parts cost. Space: one entry of the stack for each part
//! waiting.

use super::{CaseWalked, CopyFails, Crossed, Part, Sequence, Stands, Statement};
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
    /// `main`, every definition that runs it reaches is demanded.
    // tidy(ends): the parts of a body as written, a tree
    pub(super) fn walk_copy(
        &mut self,
        (layout, in_build): (Option<RigidNode>, bool),
        copy: &Copy,
        work: &mut Vec<Copy>,
        crossed: &mut Vec<Crossed>,
    ) -> Result<Option<CopyFails>, Refusal> {
        let instance = copy.mention.reading();
        // A copy of a declared function is how it crosses there.
        if let Some((_, _, variadic, _, _, _)) = self
            .machine
            .declaration(&self.writer, copy.mention.global())
            .and_then(Declaration::external)
        {
            return self.crossed_at(layout, copy.mention, &copy.values, variadic, crossed);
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
        for value in &copy.values {
            let binder = self.converting().next_binder(&telescope)?;
            let type_ = self.converting().parameter(&telescope)?;
            match value {
                Some(value) => {
                    self.converting().give(&mut telescope, *value)?;
                    self.converting().give(&mut signature, *value)?;
                    self.converting().bind(&mut declared)?;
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
                        }
                        Held::Linear | Held::Free => {
                            if let Some(fails) = self.laid_out(layout, type_)? {
                                return Ok(Some(fails));
                            }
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
        let mut parts = vec![Part {
            term: inside,
            environment: luminus_rules_conversion::layer::Converting::inside(&telescope),
            stands: Stands {
                type_: Some(result),
                held,
            },
        }];
        while let Some(part) = parts.pop() {
            if let Some(fails) = self.walk_part(
                (layout, in_build),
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
        Ok(None)
    }

    /// One part that runs: what it owes, and its parts that run pushed on
    /// `parts`.
    #[allow(clippy::too_many_arguments)]
    fn walk_part(
        &mut self,
        (layout, in_build): (Option<RigidNode>, bool),
        instance: Instance,
        part: Part,
        erased: &[crate::value::Local],
        parts: &mut Vec<Part>,
        work: &mut Vec<Copy>,
        crossed: &mut Vec<Crossed>,
    ) -> Result<Option<CopyFails>, Refusal> {
        self.state_mut().step()?;
        let Part {
            term,
            environment,
            stands,
        } = part;
        let at = |term| Part {
            term,
            environment,
            stands: Stands::UNTYPED,
        };
        match self.machine.form(&self.writer, instance, term) {
            // A definition named as a value runs where the value is
            // called: a build demands it as a call of it would.
            Form::Mention(..) => {
                if in_build {
                    let named = self
                        .machine
                        .evaluate(&self.writer, instance, term, environment)?;
                    if let Some(copy) = self.counting().demanded(named, &[], true)? {
                        work.push(copy);
                    }
                }
            }
            Form::Variable(_)
            | Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::TupleType { .. }
            | Form::Number { .. }
            | Form::Offset { .. }
            | Form::List { .. }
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
                self.copy_tuple((instance, environment, stands), &fields, parts)?;
            }
            Form::Projection { value, .. } => parts.push(at(value.term())),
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
                    (layout, in_build),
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
                    layout,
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
        });
        Ok(None)
    }

    /// A tuple that runs: each field the count's rule does not erase is
    /// walked, held inside the tuple as `stands` says the tuple is held. A
    /// field held `ghost` in a tuple in the program is erased, as an
    /// argument for a binder held `ghost` is (`language/theory.md`,
    /// Counting). Where the walk does not know the tuple's type, every
    /// field is walked.
    fn copy_tuple(
        &mut self,
        (instance, environment, stands): (Instance, Environment, Stands),
        fields: &[Term],
        parts: &mut Vec<Part>,
    ) -> Result<(), Refusal> {
        let at = |term, stands| Part {
            term,
            environment,
            stands,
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
            parts.extend(fields.iter().map(|&field| at(field, Stands::UNTYPED)));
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
                parts.push(at(field, Stands { type_, held }));
            }
            let value = self
                .machine
                .argument(&self.writer, instance, field, environment)?;
            self.converting().give(&mut telescope, value)?;
        }
        Ok(())
    }

    /// A call that runs: each argument of an instance binder computes,
    /// each argument the count's rule does not erase is walked, a
    /// definition with instance binders is a copy demanded, a declared
    /// function crosses, and a call of a function the checker runs
    /// computes. A call of a tracked function is no code, and what it is
    /// given stands where it is held `tracked`: code runs there. A call
    /// that builds a value, standing where `stands` says, holds its
    /// fields inside that value.
    #[allow(clippy::too_many_arguments)]
    // tidy(decides type_of_waiting): the type of a callee, for the telescope of its call
    fn copy_call(
        &mut self,
        (layout, in_build): (Option<RigidNode>, bool),
        (instance, environment, stands): (Instance, Environment, Stands),
        function: Term,
        arguments: &[Term],
        parts: &mut Vec<Part>,
        work: &mut Vec<Copy>,
        crossed: &mut Vec<Crossed>,
    ) -> Result<Option<CopyFails>, Refusal> {
        let at = |term| Part {
            term,
            environment,
            stands: Stands::UNTYPED,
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
                return Ok(self.counting().stuck_at(call, None)?.map(CopyFails::Stuck));
            }
            // A call of an erased function is no code, nor what it is
            // given.
            Some(Kind::Erased) => return Ok(None),
        }
        let tracked = kind == Some(Kind::Tracked);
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
            match stuck {
                Some(Some(stuck)) => return Ok(Some(CopyFails::Stuck(stuck))),
                Some(None) => {}
                None if runs => {
                    if let Some(held) =
                        self.counting()
                            .held_where_given(stands.held, type_, binder.mark, to)?
                    {
                        parts.push(Part {
                            term: arguments[position],
                            environment,
                            stands: Stands {
                                type_: Some(type_),
                                held,
                            },
                        });
                    }
                }
                None => {}
            }
            self.converting().give(&mut telescope, value)?;
        }
        let Some(mention) = mention else {
            return Ok(None);
        };
        if tracked {
            return Ok(None);
        }
        match self.machine.declaration(&self.writer, mention.global()) {
            Some(Declaration::Definition { .. }) => {
                if let Some(copy) = self.counting().demanded(head, &values, in_build)? {
                    work.push(copy);
                }
                Ok(None)
            }
            Some(Declaration::External { variadic, .. }) => {
                let values: Vec<_> = values.iter().copied().map(Some).collect();
                self.crossed_at(layout, mention, &values, variadic, crossed)
            }
            _ => Ok(None),
        }
    }

    /// A declared function called at a copy: no binder in the program as
    /// declared is erased there, and its prototype at the copy crosses.
    fn crossed_at(
        &mut self,
        layout: Option<RigidNode>,
        mention: Mention,
        values: &[Option<Value>],
        variadic: Option<u32>,
        crossed: &mut Vec<Crossed>,
    ) -> Result<Option<CopyFails>, Refusal> {
        let type_ = self.machine.declared_type(&self.writer, mention)?;
        let Some(closure) = self.converting().settled_head(type_)?.function_type() else {
            return Ok(None);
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
                return Ok(Some(CopyFails::Erases));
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
            return Ok(None);
        };
        let layout = self.machine.member_at(&self.writer, call)?;
        let crossing = self.crossing(layout, type_, variadic, Some(values))?;
        let global = mention.global();
        crossed.push(Crossed {
            block: self.machine.block_of(global).cloned(),
            member: global.member(),
            prototype: crossing.map(|crossing| crossing.prototype),
        });
        Ok(None)
    }
}

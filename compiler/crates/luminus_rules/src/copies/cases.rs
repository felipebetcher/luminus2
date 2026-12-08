//! A sequence and a case in a copy (`copies.rs`): each statement that
//! runs, and of a case the arm a known value takes, or every arm.
//!
//! Time: each statement once, and each arm walked once. Space: a frame
//! of the sequence's names, and the parts pushed.

use super::writing::{Placed, Writing, Written};
use super::{CaseWalked, CopyFails, Part, Sequence, Stands, Statement};
use luminus_copies::Node;
use luminus_rules_block_in_work::layer::HoldsWork;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::ConstructorsForRules;
use luminus_rules_use_count::layer::HoldsCounting;
use luminus_rules_use_count::log::Given;
use luminus_rules_use_count::rules_only::CompiledForRules;
use luminus_rules_use_count::rules_only::ConstantForRules;
use luminus_structures::Id;
use luminus_terms::Term;

use crate::admission::check::Check;
use crate::value::{Environment, Instance, RigidNode, Value};
use luminus_rules_block_in_work::run::{Refusal, Rule, Wrong};
use luminus_rules_conversion::class::Held;

impl<'s> Check<'s> {
    /// The environment of a branch whose fields are not known: a new
    /// variable for each name, of its field's type where the type of
    /// the scrutinee gives it.
    fn under_new_fields(
        &mut self,
        instance: Instance,
        environment: Environment,
        branch: luminus_terms::Branch,
        scrutinee_type: Option<Value>,
        constructor: Option<luminus_terms::ConstructorNumber>,
    ) -> Rule<Environment> {
        let form = self.machine.branch_form(&self.writer, instance, branch);
        let names = form.names.len();
        let fields = names - form.hypotheses.len();
        if names == 0 {
            return Ok(environment);
        }
        let mut types = Vec::with_capacity(names);
        if let (Some(type_), Some(number)) = (scrutinee_type, constructor)
            && let Some(former) = self
                .converting()
                .settled_head(type_)?
                .member_applied(self.machine.region())
        {
            let mentions = self
                .machine
                .constructor_mentions(&self.writer, former.mention());
            if let Some(&mention) = number.item(&mentions)
                && let (Some(mut telescope), _) = self.converting().fields_of(former, mention)?
            {
                while telescope.given() < telescope.count() && types.len() < fields {
                    types.push(self.converting().parameter(&telescope)?);
                    self.converting().bind(&mut telescope)?;
                }
            }
        }
        let frame = self.state_mut().values().frame(environment, names);
        for slot in 0..names {
            let type_ = types.get(slot).copied().unwrap_or(Value::sort(None));
            let local = self.state_mut().values().local(type_);
            self.state_mut()
                .values()
                .give_in_frame(frame, slot as u32, local);
        }
        Ok(Environment::of(environment, frame, names as u32))
    }

    /// A sequence that runs, statement by statement: each name it binds
    /// in the program has a layout, a constant computes, and every value
    /// bound is walked where the count's rule does not erase it: a value
    /// not written `ghost` is code whatever the class of its type
    /// (`language/syntax.md`, Bindings). Its result stands where the
    /// sequence does. A case is looked at by no binder the
    /// copy erases where it has several arms, its rest among them; a
    /// value the copy knows taken apart goes on with its constructor's
    /// arm alone, the rest of the sequence or a branch; and any other
    /// walks every arm.
    ///
    /// A build writes at `writes` each value bound that runs, to a slot
    /// where its name is in the program, and places each name; a case it
    /// decides is no statement, and a statement of another kind is not
    /// written yet. The sequence is finished once its parts are walked
    /// (`writing.rs`).
    pub(super) fn copy_sequence(
        &mut self,
        (layout, mut writes): (Option<RigidNode>, Option<(&mut Writing, Id<Node>)>),
        (instance, environment, stands): (Instance, Environment, Stands),
        sequence: &Sequence<'_>,
        erased: &[crate::value::Local],
        parts: &mut Vec<Part>,
    ) -> Result<Option<CopyFails>, Refusal> {
        let length = parts.len();
        let frame = self
            .state_mut()
            .values()
            .frame(environment, sequence.slots as usize);
        let mut given = 0;
        let mut others = sequence.others.iter();
        let mut written = Vec::new();
        let place = |writes: &mut Option<(&mut Writing, Id<Node>)>, at: u32, placed: Placed| {
            if let Some((writing, _)) = writes {
                writing.place(frame, at, placed);
            }
        };
        for statement in sequence.statements {
            let inside = Environment::of(environment, frame, given);
            let here = |term| Part {
                term,
                environment: inside,
                stands: Stands::UNTYPED,
                fills: None,
            };
            match *statement {
                Statement::Bind {
                    type_,
                    mark,
                    constant,
                    value,
                } => {
                    let type_ = { self.machine.evaluate(&self.writer, instance, type_, inside) }?;
                    let bound = { self.machine.argument(&self.writer, instance, value, inside) }?;
                    if constant {
                        if let Some(stuck) = self.counting().stuck_at(bound, Some(type_))? {
                            return Ok(Some(CopyFails::Stuck(stuck)));
                        }
                        place(&mut writes, given, Placed::Known);
                    } else if let Some(held) = self.counting().held_where_given(
                        Held::Linear,
                        type_,
                        mark,
                        Given::name(),
                    )? {
                        let in_program = matches!(held, Held::Linear | Held::Free);
                        if in_program && let Some(fails) = self.laid_out(layout, type_)? {
                            return Ok(Some(fails));
                        }
                        let mut fills = None;
                        if let Some((writing, _)) = writes.as_mut() {
                            let slot = in_program.then(|| writing.slot());
                            let node = writing.copies.reserve();
                            writing.place(frame, given, slot.map_or(Placed::Erased, Placed::Slot));
                            written.push(Written::Bind(slot, node));
                            fills = Some(node);
                        }
                        parts.push(Part {
                            term: value,
                            environment: inside,
                            stands: Stands {
                                type_: Some(type_),
                                held,
                            },
                            fills,
                        });
                    } else {
                        place(&mut writes, given, Placed::Erased);
                    }
                    self.state_mut().values().give_in_frame(frame, given, bound);
                    given += 1;
                }
                Statement::Open { value, names } => {
                    parts.push(here(value));
                    // The names of a value erased are erased; a value in
                    // the program taken apart is not written yet.
                    if let Some((writing, _)) = writes.as_mut() {
                        let opened =
                            match self.machine.form(&self.writer, instance, value).variable() {
                                Some(index) => {
                                    let (at, position) = self.machine.place_of(inside, index)?;
                                    writing.placed(at, position)
                                }
                                None => None,
                            };
                        match opened {
                            Some(Placed::Erased) => {
                                for field in 0..names {
                                    writing.place(frame, given + field, Placed::Erased);
                                }
                            }
                            Some(Placed::Slot(_) | Placed::Known) | None => {
                                written.push(Written::Unwritten);
                            }
                        }
                    }
                    let opened = { self.machine.argument(&self.writer, instance, value, inside) }?;
                    for field in 0..names {
                        let projected = self.machine.project(&self.writer, opened, field)?;
                        self.state_mut()
                            .values()
                            .give_in_frame(frame, given + field, projected);
                    }
                    given += names;
                }
                Statement::Case { scrutinee, rest } => {
                    let (arms, default) = others.next().ok_or(Wrong::malformed())?;
                    let case = (scrutinee, &arms[..], *default);
                    let into = Some((frame, given, rest));
                    match self.copy_case((instance, inside, stands), case, into, erased, parts)? {
                        CaseWalked::Past(names) => given += names,
                        CaseWalked::Ends(fails) => {
                            if let Some((writing, node)) = writes {
                                written.push(Written::Unwritten);
                                let result = writing.copies.reserve();
                                writing.wait(length, node, written, result);
                            }
                            return Ok(fails);
                        }
                    }
                }
                Statement::Join { type_, value, rest } => {
                    let type_ = { self.machine.evaluate(&self.writer, instance, type_, inside) }?;
                    let join = self.state_mut().values().local(type_);
                    self.state_mut().values().give_in_frame(frame, given, join);
                    given += 1;
                    let held = self.converting().held(None, type_, Held::Linear)?;
                    parts.push(Part {
                        term: value,
                        environment: Environment::of(environment, frame, given),
                        stands: Stands {
                            type_: Some(type_),
                            held,
                        },
                        fills: None,
                    });
                    if writes.is_some() {
                        written.push(Written::Unwritten);
                    }
                    // A label: its parameters are names of the rest.
                    if let Some(count) = rest {
                        let mut telescope = match self.converting().telescope(type_) {
                            Ok(telescope) => Some(telescope),
                            Err(Refusal::Wrong(Wrong::Bound(budget))) => {
                                return Err(Wrong::Bound(budget).into());
                            }
                            Err(_) => None,
                        };
                        for slot in 0..count {
                            let type_ = match &mut telescope {
                                Some(telescope) if telescope.given() < telescope.count() => {
                                    let type_ = self.converting().parameter(telescope)?;
                                    self.converting().bind(telescope)?;
                                    type_
                                }
                                _ => Value::sort(None),
                            };
                            let parameter = self.state_mut().values().local(type_);
                            self.state_mut()
                                .values()
                                .give_in_frame(frame, given + slot, parameter);
                        }
                        given += count;
                    }
                }
            }
        }
        let mut fills = None;
        if let Some((writing, node)) = writes {
            let result = writing.copies.reserve();
            writing.wait(length, node, written, result);
            fills = Some(result);
        }
        parts.push(Part {
            term: sequence.result,
            environment: Environment::of(environment, frame, sequence.slots),
            stands,
            fills,
        });
        Ok(None)
    }

    /// A case written in a body, in the environment it stands in: a
    /// statement, whose rest gives the names of `into`, the frame of its
    /// sequence, from the names given there on, or a `match`. The value it
    /// takes apart is a part, and the arm it takes another; where that
    /// value waits, every arm is, and the rest goes on over new
    /// variables. An arm stands where the case does. An erased value
    /// taken apart by more than one arm stops the copy.
    pub(super) fn copy_case(
        &mut self,
        (instance, inside, stands): (Instance, Environment, Stands),
        (scrutinee, arms, default): (
            Term,
            &[(luminus_terms::ConstructorNumber, luminus_terms::Branch)],
            Option<luminus_terms::Branch>,
        ),
        into: Option<(
            crate::value::Frame,
            u32,
            (luminus_terms::ConstructorNumber, u32, u32),
        )>,
        erased: &[crate::value::Local],
        parts: &mut Vec<Part>,
    ) -> Result<CaseWalked, Refusal> {
        parts.push(Part {
            term: scrutinee,
            environment: inside,
            stands: Stands::UNTYPED,
            fills: None,
        });
        let taken = self
            .machine
            .evaluate(&self.writer, instance, scrutinee, inside)?;
        // What the copy knows, with no definition opened: a value that
        // only running the program would give is not known here.
        let taken = self.converting().settled_forced(taken)?;
        let count = arms.len() + usize::from(default.is_some()) + usize::from(into.is_some());
        if let Some(local) = taken.local()
            && erased.contains(&local)
            && count > 1
        {
            return Ok(CaseWalked::Ends(Some(CopyFails::Erases)));
        }
        let taken = taken.value();
        let constructor = into.map(|(_, _, (constructor, ..))| constructor);
        match self.machine.taken(&self.writer, taken)? {
            Some((number, arguments)) if Some(number) == constructor => {
                let Some((frame, given, (_, names, hypotheses))) = into else {
                    return Err(Wrong::malformed().into());
                };
                let fields = names - hypotheses;
                let of_fields = arguments.first(fields).ok_or(Wrong::malformed())?;
                for field in 0..fields {
                    let value = self
                        .machine
                        .region()
                        .argument(of_fields, field)
                        .ok_or(Wrong::malformed())?;
                    self.state_mut()
                        .values()
                        .give_in_frame(frame, given + field, value);
                }
                for hypothesis in fields..names {
                    let proof = self.state_mut().values().local(Value::sort(None));
                    self.state_mut()
                        .values()
                        .give_in_frame(frame, given + hypothesis, proof);
                }
                Ok(CaseWalked::Past(names))
            }
            // Of another constructor, the sequence is its arm; a case
            // with none for it goes nowhere: the rule found that no value
            // of it reaches the case.
            Some((number, arguments)) => {
                let Some(arm) = arms
                    .iter()
                    .find(|(arm, _)| *arm == number)
                    .map(|(_, branch)| *branch)
                    .or(default)
                else {
                    return Ok(CaseWalked::Ends(None));
                };
                let (environment, body) = {
                    let form = self.machine.branch_form(&self.writer, instance, arm);
                    let fields = (form.names.len() - form.hypotheses.len()) as u32;
                    let of_fields = arguments.first(fields).ok_or(Wrong::malformed())?;
                    let body = form.body;
                    Ok::<_, Wrong>((
                        self.machine.under_names(
                            &self.writer,
                            instance,
                            inside,
                            of_fields,
                            form,
                        )?,
                        body,
                    ))
                }?;
                parts.push(Part {
                    term: body,
                    environment,
                    stands,
                    fills: None,
                });
                Ok(CaseWalked::Ends(None))
            }
            None => {
                let type_ = self.converting().matched_type(taken)?;
                for &(number, branch) in arms {
                    let environment =
                        self.under_new_fields(instance, inside, branch, type_, Some(number))?;
                    let body = self
                        .machine
                        .branch_form(&self.writer, instance, branch)
                        .body;
                    parts.push(Part {
                        term: body,
                        environment,
                        stands,
                        fills: None,
                    });
                }
                if let Some(branch) = default {
                    let environment =
                        self.under_new_fields(instance, inside, branch, None, None)?;
                    let body = self
                        .machine
                        .branch_form(&self.writer, instance, branch)
                        .body;
                    parts.push(Part {
                        term: body,
                        environment,
                        stands,
                        fills: None,
                    });
                }
                let Some((frame, given, (_, names, _))) = into else {
                    return Ok(CaseWalked::Ends(None));
                };
                for slot in 0..names {
                    let local = self.state_mut().values().local(Value::sort(None));
                    self.state_mut()
                        .values()
                        .give_in_frame(frame, given + slot, local);
                }
                Ok(CaseWalked::Past(names))
            }
        }
    }
}

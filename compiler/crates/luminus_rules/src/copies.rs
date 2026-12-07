//! The copies a program makes (`language/values.md`, Keys;
//! `language/compilation.md`, Layout, Instances, Declared functions).
//!
//! **A copy** is a definition that runs and the value forms of its
//! instance binders: its keys, its `Type` binders and its binders of a
//! family of types. Two copies are one where the member is one and each
//! value converts, read as a structure: Zig keys an instance by its
//! generic owner and its interned comptime arguments (`InternPool`,
//! `getFuncInstance`), rustc by a definition and its generic arguments
//! (`rustc_monomorphize/src/collector.rs`, `MonoItem`).
//!
//! **The walk.** A copy is read off the body of its member through the
//! member's reading, as evaluation reads it, so any check walks any
//! copy: its environment gives each instance binder its value, and every
//! other binder a new variable of its type there. Only the parts that run
//! are walked: no type, no argument of a binder held `ghost` or erased
//! at the copy, no body of a function that does not run. At each node it
//! asks what a copy owes and nothing else:
//!
//! - a `constant` statement, and the argument of a key or of a `Type`
//!   binder at a call, computes to a value form (`constant.rs`,
//!   `stuck_at`), and so does a call of a function the checker runs.
//!   Which arguments those are is the rule of the call's reading
//!   (`computed_argument`), and a parameter of a constructor's former is
//!   none: it comes from the type, given where nothing runs;
//! - a binder that runs, held `linear` or `free` at the copy, and the
//!   result of the copy where it is held so, has a layout (`layout.rs`);
//! - a call of a declared function: no binder in the program as declared
//!   is erased there, and its prototype with its `Type` arguments and
//!   keys known is read (`crossing.rs`), for the run to judge whether it
//!   is a C function and what of it does not cross;
//! - a case of several arms on a binder the copy erases cannot run;
//! - a case on a value the copy knows takes only its constructor's arm:
//!   a `match` on a key is decided in each copy;
//! - a call of a definition with instance binders, whose instance
//!   arguments are value forms there, is a copy demanded in turn.
//!
//! The copies are walked from a work list, each once, so a copy reached
//! on many paths costs one walk. No walk meets a cycle that grows: every
//! cycle of the block in work was checked first (LUS6004, ECMA-335
//! II.9.2's finite closure), and each block below was admitted. What
//! stops a copy is said at the call that demanded the first copy of the
//! chain, in the definition being checked, with the copy where it
//! stopped: rustc notes "the above error was encountered while
//! instantiating" at the use that chose the arguments.
//!
//! What a type needs is read off what is written, never inferred: a
//! binder's type is on its binder, a field's is its constructor's
//! telescope at the type of what is taken apart, and a callee's is its
//! declared type or that of the variable it is.
//!
//! Time: for each copy, its body once, beside what evaluation, `layout`
//! and the computed parts cost; each copy demanded is compared with the
//! copies of its member so far. Space: the copies and their values, and
//! one entry of the work list for each part waiting to be walked.

use luminus_rules_block_in_work::layer::HoldsWork;
use luminus_rules_conversion::checked::ComputedArgument;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::CheckedForRules;
use luminus_rules_conversion::rules_only::ClassForRules;
use luminus_rules_conversion::rules_only::ConstructorsForRules;
use luminus_rules_conversion::rules_only::KnownForRules;
use luminus_rules_conversion::rules_only::QuestionsForRules;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_rules_use_count::layer::{HoldsCountKept, HoldsCounting};
use luminus_rules_use_count::rules_only::CompiledForRules;
use luminus_rules_use_count::rules_only::ConstantForRules;
use luminus_terms::{Class, Declaration, Form, Kind, Kinded, Primitive, SequenceStatement, Term};
use luminus_values::value::ValueForm;

use crate::admission::check::Check;
use crate::crossing::Prototype;
use crate::value::{ClosureNode, Environment, Instance, Mention, RigidNode, Value};
use luminus_rules_block_in_work::run::CopyStopped;
use luminus_rules_block_in_work::run::Spot;
use luminus_rules_block_in_work::run::{Refusal, Rule, Wrong};
use luminus_rules_conversion::class::Held;
use luminus_rules_conversion::undecided::Conversion;
use luminus_rules_use_count::faults::StuckAt;
use luminus_rules_use_count::replay::compiled::Copy;
use luminus_structures::Map;

/// What stops a copy.
#[derive(Clone, Copy, Debug)]
pub enum CopyFails {
    /// A part the checker computes is stuck at the copy (LUS2029).
    Stuck(StuckAt),
    /// A binder that runs has a type with no layout at the copy, or a
    /// declared function a binder whose layout is stuck (LUS6002).
    NoLayout(Value),
    /// The copy erases a binder that a declared function takes in the
    /// program, or that a `match` of several arms looks at (LUS6008).
    Erases,
}

impl CopyFails {
    /// What stopped the copy, with no value of the check.
    #[must_use]
    pub fn stopped(&self) -> CopyStopped {
        match self {
            Self::Stuck(_) => CopyStopped::Stuck,
            Self::NoLayout(_) => CopyStopped::NoLayout,
            Self::Erases => CopyStopped::Erases,
        }
    }
}

/// A declared function a copy calls, and how it crosses there: its C
/// type, none where the layout of a part stays stuck. Whether it is a C
/// function or an instruction of the backend's table, and so what does
/// not cross, is the run's to say (`luminus_checker_report`, `copies.rs`).
#[derive(Clone, Debug)]
pub struct Crossed {
    /// The block of the declared function, none for the block in work.
    pub block: Option<std::sync::Arc<luminus_terms::Block>>,
    pub member: luminus_terms::Member,
    pub prototype: Option<Prototype>,
}

/// What walking a copy and the copies it demands found: the first that
/// stopped, with what stopped it and the member of that copy; and each
/// declared function they call, as it crosses.
#[derive(Clone, Debug)]
struct Copied {
    stopped: Option<(CopyFails, luminus_terms::Member)>,
    crossed: Vec<Crossed>,
}

/// What stopped a copy demanded: what, the member whose body demanded
/// it, and the place of the call.
type Stopped = (CopyFails, Option<luminus_terms::Member>, Spot);

/// What the copies a block demanded gave: each that stopped, and each
/// declared function they call, as it crosses.
#[derive(Clone)]
pub struct CopiesWalked {
    pub stopped: Vec<Stopped>,
    /// Each declared function a copy calls, with the place of the call
    /// that demanded the first copy of its chain.
    pub crossed: Vec<(Crossed, Spot)>,
}

/// The copies a check walked, each once, with what stopped it.
#[derive(Debug, Default)]
struct Copies {
    walked: Vec<(Copy, Option<CopyFails>)>,
}

/// A part of a body to walk where it runs, in its environment.
#[derive(Clone, Copy)]
struct Part2 {
    term: Term,
    environment: Environment,
}

/// A statement of a sequence, as much of it as the walk reads.
#[derive(Clone, Copy)]
enum Statement {
    Bind {
        type_: Term,
        mark: Option<Class>,
        constant: bool,
        value: Term,
    },
    Open {
        value: Term,
        names: u32,
    },
    /// A case, with its rest's constructor, how many names that binds,
    /// and how many of them are hypotheses.
    Case {
        scrutinee: Term,
        rest: (luminus_terms::ConstructorNumber, u32, u32),
    },

    Join {
        type_: Term,
        value: Term,
        rest: Option<u32>,
    },
}

/// The branches of each case, in order.
type OtherArms = Vec<(
    Vec<(luminus_terms::ConstructorNumber, luminus_terms::Branch)>,
    Option<luminus_terms::Branch>,
)>;

/// A sequence, read off its term.
struct Sequence<'a> {
    statements: &'a [Statement],
    others: &'a OtherArms,
    slots: u32,
    result: Term,
}

/// How the walk of a case goes on: past it, with how many names it gave
/// the sequence, or not, with what it found.
enum CaseWalked {
    Past(u32),
    Ends(Option<CopyFails>),
}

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
        if demanded.is_empty() {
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
            let copied = self.copied(layout, copy, &mut copies)?;
            crossed.extend(copied.crossed.into_iter().map(|each| (each, place)));
            if let Some((fails, _)) = copied.stopped {
                stopped.push((fails, member, place));
            }
        }
        Ok(CopiesWalked { stopped, crossed })
    }

    /// Walks a copy and every copy it demands, each once in a check; a
    /// copy walked before answers as it did. `layout` is the member
    /// `layout`, none where the run has none, and no layout is asked.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    // tidy(ends): each copy once in a check, by `walked_before`
    fn copied(
        &mut self,
        layout: Option<Value>,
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
            let walked = self.walk_copy(layout, &copy, &mut work, &mut crossed);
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

    /// The walk of one copy: what stops it, none where nothing does. The
    /// copies it demands go on `work`, and the declared functions it
    /// calls on `crossed`.
    // tidy(ends): the parts of a body as written, a tree
    fn walk_copy(
        &mut self,
        layout: Option<RigidNode>,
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
        if matches!(
            self.converting().held(None, result, Held::Linear)?,
            Held::Linear | Held::Free
        ) && let Some(fails) = self.laid_out(layout, result)?
        {
            return Ok(Some(fails));
        }
        let Some((_, _, inside)) = self.machine.form(&self.writer, instance, body).function()
        else {
            return Err(Wrong::malformed().into());
        };
        let mut parts = vec![Part2 {
            term: inside,
            environment: luminus_rules_conversion::layer::Converting::inside(&telescope),
        }];
        while let Some(part) = parts.pop() {
            if let Some(fails) =
                self.walk_part(layout, instance, part, &erased, &mut parts, work, crossed)?
            {
                return Ok(Some(fails));
            }
        }
        Ok(None)
    }

    /// Whether a type has a layout at the copy: what stops it where it
    /// has none.
    fn laid_out(
        &mut self,
        layout: Option<RigidNode>,
        type_: Value,
    ) -> Result<Option<CopyFails>, Wrong> {
        let Some(call) = layout else {
            return Ok(None);
        };
        Ok(match self.counting().has_layout(call, type_)? {
            true => None,
            false => Some(CopyFails::NoLayout(type_)),
        })
    }

    /// One part that runs: what it owes, and its parts that run pushed on
    /// `parts`.
    #[allow(clippy::too_many_arguments)]
    fn walk_part(
        &mut self,
        layout: Option<RigidNode>,
        instance: Instance,
        part: Part2,
        erased: &[crate::value::Local],
        parts: &mut Vec<Part2>,
        work: &mut Vec<Copy>,
        crossed: &mut Vec<Crossed>,
    ) -> Result<Option<CopyFails>, Refusal> {
        self.state_mut().step()?;
        let Part2 { term, environment } = part;
        let at = |term| Part2 { term, environment };
        match self.machine.form(&self.writer, instance, term) {
            Form::Variable(_)
            | Form::Mention(..)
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
            Form::Tuple { fields } => parts.extend(fields.iter().map(at)),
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
                    layout,
                    instance,
                    environment,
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
                    (instance, environment),
                    &sequence,
                    erased,
                    parts,
                );
            }
            Form::Match(case) => {
                let case = luminus_terms::CaseAt::Match(case);
                let arms: Vec<_> = case.own().collect();
                let walked = self.copy_case(
                    (instance, environment),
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
        part: Part2,
        parts: &mut Vec<Part2>,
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
        parts.push(Part2 {
            term: body,
            environment: luminus_rules_conversion::layer::Converting::inside(&telescope),
        });
        Ok(None)
    }

    /// A call that runs: each argument of an instance binder computes,
    /// each argument in the program is walked, a definition with instance
    /// binders is a copy demanded, a declared function crosses, and a
    /// call of a function the checker runs computes.
    #[allow(clippy::too_many_arguments)]
    // tidy(as_it_stands): the head of a call a copy walks, as it stands: an unknown there is read
    // by its type (`type_of_waiting`), as every head that is no function
    // tidy(decides type_of_waiting): the type of a callee, for the telescope of its call
    fn copy_call(
        &mut self,
        layout: Option<RigidNode>,
        instance: Instance,
        environment: Environment,
        function: Term,
        arguments: &[Term],
        parts: &mut Vec<Part2>,
        work: &mut Vec<Copy>,
        crossed: &mut Vec<Crossed>,
    ) -> Result<Option<CopyFails>, Refusal> {
        let at = |term| Part2 { term, environment };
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
        // As it stands: an unknown at the head is read by its type
        // below, as every head that is no function.
        let weak = self.converting().weak_head(head)?.as_it_stands();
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
        match telescope.kind() {
            Some(Kind::Runs) | None => {}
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
            // A call of an erased or a tracked function is no code.
            Some(Kind::Erased | Kind::Tracked) => return Ok(None),
        }
        // A parameter of the former of a constructor is given where
        // nothing runs, as the rule of the call gives it.
        let parameters = match mention {
            Some(mention) => self
                .converting()
                .constructor_parameters(mention.global())?
                .unwrap_or(0),
            None => 0,
        };
        let kind = telescope.kind();
        for (position, &value) in values.iter().enumerate() {
            if telescope.given() >= telescope.count() {
                break;
            }
            let binder = self.converting().next_binder(&telescope)?;
            let type_ = self.converting().parameter(&telescope)?;
            let runs = position as u32 >= parameters;
            let computes = match runs {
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
                None if runs
                    && matches!(
                        self.converting().held(binder.mark, type_, Held::Linear)?,
                        Held::Linear | Held::Free
                    ) =>
                {
                    parts.push(at(arguments[position]));
                }
                None => {}
            }
            self.converting().give(&mut telescope, value)?;
        }
        let Some(mention) = mention else {
            return Ok(None);
        };
        match self.machine.declaration(&self.writer, mention.global()) {
            Some(Declaration::Definition { .. }) => {
                if let Some(copy) = self.counting().demanded(head, &values)? {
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
    /// bound is walked where it runs. A case is looked at by no binder the
    /// copy erases where it has several arms, its rest among them; a
    /// value the copy knows taken apart goes on with its constructor's
    /// arm alone, the rest of the sequence or a branch; and any other
    /// walks every arm.
    fn copy_sequence(
        &mut self,
        layout: Option<RigidNode>,
        (instance, environment): (Instance, Environment),
        sequence: &Sequence<'_>,
        erased: &[crate::value::Local],
        parts: &mut Vec<Part2>,
    ) -> Result<Option<CopyFails>, Refusal> {
        let frame = self
            .state_mut()
            .values()
            .frame(environment, sequence.slots as usize);
        let mut given = 0;
        let mut others = sequence.others.iter();
        for statement in sequence.statements {
            let inside = Environment::of(environment, frame, given);
            let here = |term| Part2 {
                term,
                environment: inside,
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
                    } else if matches!(
                        self.converting().held(mark, type_, Held::Linear)?,
                        Held::Linear | Held::Free
                    ) {
                        if let Some(fails) = self.laid_out(layout, type_)? {
                            return Ok(Some(fails));
                        }
                        parts.push(here(value));
                    }
                    self.state_mut().values().give_in_frame(frame, given, bound);
                    given += 1;
                }
                Statement::Open { value, names } => {
                    parts.push(here(value));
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
                    match self.copy_case((instance, inside), case, into, erased, parts)? {
                        CaseWalked::Past(names) => given += names,
                        CaseWalked::Ends(fails) => return Ok(fails),
                    }
                }
                Statement::Join { type_, value, rest } => {
                    let type_ = { self.machine.evaluate(&self.writer, instance, type_, inside) }?;
                    let join = self.state_mut().values().local(type_);
                    self.state_mut().values().give_in_frame(frame, given, join);
                    given += 1;
                    parts.push(Part2 {
                        term: value,
                        environment: Environment::of(environment, frame, given),
                    });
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
        parts.push(Part2 {
            term: sequence.result,
            environment: Environment::of(environment, frame, sequence.slots),
        });
        Ok(None)
    }

    /// A case written in a body, in the environment it stands in: a
    /// statement, whose rest gives the names of `into`, the frame of its
    /// sequence, from the names given there on, or a `match`. The value it
    /// takes apart is a part, and the arm it takes another; where that
    /// value waits, every arm is, and the rest goes on over new
    /// variables. An erased value taken apart by more than one arm stops
    /// the copy.
    fn copy_case(
        &mut self,
        (instance, inside): (Instance, Environment),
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
        parts: &mut Vec<Part2>,
    ) -> Result<CaseWalked, Refusal> {
        let here = |term| Part2 {
            term,
            environment: inside,
        };
        parts.push(here(scrutinee));
        let taken = self
            .machine
            .evaluate(&self.writer, instance, scrutinee, inside)?;
        let taken = self.converting().settled_head(taken)?;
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
                parts.push(Part2 {
                    term: body,
                    environment,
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
                    parts.push(Part2 {
                        term: body,
                        environment,
                    });
                }
                if let Some(branch) = default {
                    let environment =
                        self.under_new_fields(instance, inside, branch, None, None)?;
                    let body = self
                        .machine
                        .branch_form(&self.writer, instance, branch)
                        .body;
                    parts.push(Part2 {
                        term: body,
                        environment,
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

/// The instance binders of the members of one block, and how the calls
/// between them hand each to another: the graph of ECMA-335 II.9.2 over
/// (member, binder) in place of (type, parameter). An edge goes from a
/// binder of the caller that an argument names to the callee's binder
/// it is given to; it grows where the argument is not that binder
/// itself. A cycle through a growing edge makes copies without end
/// (LUS6004): Kennedy and Pierce, "On decidability of nominal subtyping
/// with variance" (2007), section 5.2, show that such a cycle is exactly
/// what makes the closure infinite.
///
/// Time: O(binders + edges), one walk of Tarjan's parts
/// (`luminus_structures::strongly_connected`). Space: the same.
#[derive(Debug)]
pub struct Cycles<P> {
    // tidy(table): no answer: the place of each binder among the nodes of the graph of copies
    binders: Map<(luminus_terms::Member, u32), usize>,
    edges: Vec<(usize, usize, bool, P)>,
}

impl<P> Default for Cycles<P> {
    fn default() -> Self {
        Self {
            binders: Map::default(),
            edges: Vec::new(),
        }
    }
}

impl<P: Clone> Cycles<P> {
    fn binder(&mut self, member: luminus_terms::Member, position: u32) -> usize {
        let count = self.binders.len();
        *self.binders.entry((member, position)).or_insert(count)
    }

    /// A call hands the binder `from` of its caller, named in the
    /// argument of the binder `to` of its callee, both members of the
    /// block; `grows` where the argument is not that binder itself.
    pub fn hands(
        &mut self,
        from: (luminus_terms::Member, u32),
        to: (luminus_terms::Member, u32),
        grows: bool,
        place: P,
    ) {
        let from = self.binder(from.0, from.1);
        let to = self.binder(to.0, to.1);
        self.edges.push((from, to, grows, place));
    }

    /// The place of each edge that grows inside a cycle, in the order
    /// the edges were given.
    #[must_use]
    pub fn growing(&self) -> Vec<P> {
        let mut out = vec![Vec::new(); self.binders.len()];
        for &(from, to, _, _) in &self.edges {
            out[from].push(to);
        }
        let mut part = vec![0; self.binders.len()];
        for (number, members) in luminus_structures::strongly_connected(&out)
            .into_iter()
            .enumerate()
        {
            for binder in members {
                part[binder] = number;
            }
        }
        self.edges
            .iter()
            .filter(|(from, to, grows, _)| *grows && part[*from] == part[*to])
            .map(|(_, _, _, place)| place.clone())
            .collect()
    }
}

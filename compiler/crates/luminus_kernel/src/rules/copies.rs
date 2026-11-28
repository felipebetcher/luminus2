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
//!   `stuck_at`), and so does a call of a function the checker runs;
//! - a binder that runs, held `linear` or `free` at the copy, and the
//!   result of the copy where it is held so, has a layout (`layout.rs`);
//! - a call of a declared function: no binder in the program as declared
//!   is erased there, and its prototype with its `Type` arguments and
//!   keys known is read (`crossing.rs`), for the run to judge whether it
//!   is a C function and what of it does not cross;
//! - a `match` of several arms on a binder the copy erases cannot run;
//! - a `match` and a statement that takes apart a value the copy knows
//!   take only its constructor's branch: a `match` on a key is decided in
//!   each copy;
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

use luminus_terms::{Class, Declaration, Form, Kind, Kinded, Primitive, SequenceStatement, Term};

use crate::rules::check::Check;
use crate::rules::class::Held;
use crate::rules::count::Spot;
use crate::rules::count::StuckAt;
use crate::rules::crossing::Prototype;
use crate::rules::run::{Conversion, Part, Refusal, Wrong};
use crate::rules::value::{ClosureNode, Environment, Head, Instance, Mention, RigidNode, Value};
use luminus_structures::Map;

/// A copy: a definition that runs, and the value of each of its instance
/// binders, by position; none for a binder that is not one.
#[derive(Clone, Debug)]
pub struct Copy {
    mention: Mention,
    values: Vec<Option<Value>>,
}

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

/// What stops a copy, as a reason of a refusal names it
/// (`Wrong::CopyFails`): each is its own error (LUS2029, LUS6002,
/// LUS6008).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum CopyStopped {
    Stuck,
    NoLayout,
    Erases,
}

/// A declared function a copy calls, and how it crosses there: its C
/// type, none where the layout of a part stays stuck. Whether it is a C
/// function or an instruction of the backend's table, and so what does
/// not cross, is the run's to say (`luminus_elaborator`, `copies.rs`).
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
pub struct Copied {
    pub stopped: Option<(CopyFails, luminus_terms::Member)>,
    pub crossed: Vec<Crossed>,
}

/// A copy a call demanded: the copy, the member whose body holds the
/// call, and the place of the call.
pub type Demanded = (Copy, Option<luminus_terms::Member>, Spot);

/// What stopped a copy demanded: what, the member whose body demanded
/// it, and the place of the call.
pub type Stopped = (CopyFails, Option<luminus_terms::Member>, Spot);

/// What the copies a block demanded gave: each that stopped, and each
/// declared function they call, as it crosses.
pub struct CopiesWalked {
    pub stopped: Vec<Stopped>,
    /// Each declared function a copy calls, with the place of the call
    /// that demanded the first copy of its chain.
    pub crossed: Vec<(Crossed, Spot)>,
}

/// The copies a check walked, each once, with what stopped it.
#[derive(Debug, Default)]
pub struct Copies {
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
    Take {
        value: Term,
        constructor: u32,
        names: u32,
        hypotheses: u32,
    },

    Join {
        type_: Term,
        value: Term,
        rest: Option<u32>,
    },
}

/// The other arms of each statement that takes a value apart, in order.
type OtherArms = Vec<(
    Vec<(u32, luminus_terms::Branch)>,
    Option<luminus_terms::Branch>,
)>;

/// A sequence, read off its term.
struct Sequence<'a> {
    statements: &'a [Statement],
    others: &'a OtherArms,
    slots: u32,
    result: Term,
}

impl<'s> Check<'s> {
    /// The copy a call demands: its callee a definition whose function
    /// runs and has instance binders, and each argument of an instance
    /// binder a value form. None for any other call.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub(crate) fn demanded(
        &mut self,
        function: Value,
        arguments: &[Value],
    ) -> Result<Option<Copy>, Wrong> {
        let mention = match self.definition_named(function)? {
            Some(mention) => mention,
            // A declared function crosses at the values it is given.
            None => match self.state.force(&self.work, function)? {
                Value::Rigid(rigid)
                    if self.state.region.rigids[rigid.0].arguments.is_none()
                        && matches!(
                            self.state.declaration(
                                &self.work,
                                self.state.region.rigids[rigid.0].global(),
                                Part::Kind
                            ),
                            Some(Declaration::External { .. })
                        ) =>
                {
                    self.state.region.rigids[rigid.0].mention
                }
                _ => return Ok(None),
            },
        };
        let external = matches!(
            self.state
                .declaration(&self.work, mention.global(), Part::Kind),
            Some(Declaration::External { .. })
        );
        if !external && self.runs(mention)?.is_none() {
            return Ok(None);
        }
        let type_ = self.state.declared_type(&self.work, mention)?;
        let Value::FunctionType(closure) = self.weak_head(type_)? else {
            return Ok(None);
        };
        let mut telescope = self.telescope_of(closure)?;
        let mut values = Vec::with_capacity(arguments.len());
        let mut any = false;
        for &argument in arguments {
            if telescope.given() >= telescope.count() {
                return Ok(None);
            }
            let binder = self.next_binder(&telescope)?;
            let type_ = self.parameter(&telescope)?;
            if binder.constant || self.chosen_at_compile_time(type_)? {
                match self.stuck_at(argument, Some(type_)) {
                    Ok(None) if !self.names_a_constant(argument)? => {}
                    Ok(_) => return Ok(None),
                    Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => return Err(wrong),
                    Err(Refusal::Stuck(_)) => return Ok(None),
                }
                values.push(Some(argument));
                any = true;
            } else {
                values.push(None);
            }
            self.give(&mut telescope, argument)?;
        }
        Ok(any.then_some(Copy { mention, values }))
    }

    /// The copies the replays of the block demanded since they were last
    /// taken, each with the member whose body demanded it and the place
    /// of its call.
    pub fn take_demanded(&mut self) -> Vec<Demanded> {
        std::mem::take(&mut self.count.demanded)
    }

    /// Walks each copy the block demanded, and the copies they demand,
    /// each once: what stops the first that stops, with the member that
    /// demanded it and the place of its call; and each declared function
    /// they call, as it crosses. Asked when the block ends, once no cycle
    /// of it grows (LUS6004).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn copies_demanded(&mut self) -> Result<CopiesWalked, Wrong> {
        let demanded = self.take_demanded();
        if demanded.is_empty() {
            return Ok(CopiesWalked {
                stopped: Vec::new(),
                crossed: Vec::new(),
            });
        }
        let layout = self.layout_member()?;
        let layout = layout.map(|node| self.state.region.rigid(node));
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
    pub(crate) fn copied(
        &mut self,
        layout: Option<Value>,
        copy: Copy,
        copies: &mut Copies,
    ) -> Result<Copied, Wrong> {
        let layout = match layout {
            Some(layout) => match self.weak_head(layout)? {
                Value::Rigid(rigid) => Some(RigidNode {
                    mention: self.state.region.rigids[rigid.0].mention,
                    arguments: None,
                }),
                _ => None,
            },
            None => None,
        };
        let mut crossed = Vec::new();
        let mut work = vec![copy];
        while let Some(copy) = work.pop() {
            if let Some(stopped) = self.walked_before(&copy, copies)? {
                match stopped {
                    Some(fails) => {
                        return Ok(Copied {
                            stopped: Some((fails, copy.mention.global().member)),
                            crossed,
                        });
                    }
                    None => continue,
                }
            }
            let member = copy.mention.global().member;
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
            if other.source != global.source
                || other.member != global.member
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
                        if self.conversion(*left, *right)? != Conversion::Equal {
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

    /// The definition a function value names, with no argument given.
    fn definition_named(&mut self, function: Value) -> Result<Option<Mention>, Wrong> {
        // As written: its head opened would be the function it is.
        Ok(match self.state.force(&self.work, function)? {
            Value::Neutral(neutral) => {
                let node = self.state.region.neutrals[neutral.0];
                match (node.head, node.elimination) {
                    (Head::Definition(mention), None) => Some(mention),
                    _ => None,
                }
            }
            _ => None,
        })
    }

    /// The body of a definition whose value is a function that runs.
    fn runs(&mut self, mention: Mention) -> Result<Option<Term>, Wrong> {
        let Some(Declaration::Definition { body, .. }) =
            self.state
                .declaration(&self.work, mention.global(), Part::Body)
        else {
            return Ok(None);
        };
        Ok(matches!(
            self.state.form(&self.work, mention.reading(), body),
            Form::Function {
                kind: Kinded::Is(Kind::Runs),
                ..
            }
        )
        .then_some(body))
    }

    /// The member `layout` the block states it read (`Stating::Layout`),
    /// as the call of no type; none where it states none.
    ///
    /// # Errors
    ///
    /// `NoRule` where what is stated is no `layout`, and the bound of the
    /// check.
    pub(crate) fn layout_member(&mut self) -> Result<Option<RigidNode>, Wrong> {
        let Some((_, value)) = self.stated_mention(luminus_terms::Stating::Layout, None)? else {
            return Ok(None);
        };
        Ok(match self.weak_head(value)? {
            Value::Rigid(rigid) => Some(RigidNode {
                mention: self.state.region.rigids[rigid.0].mention,
                arguments: None,
            }),
            _ => None,
        })
    }

    /// Whether a type that a binder in the program holds has a layout:
    /// laid out, or stuck only at constants of the definition in work,
    /// which each copy gives values (`language/compilation.md`, Layout).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub(crate) fn has_layout(&mut self, layout: RigidNode, type_: Value) -> Result<bool, Wrong> {
        let Some(words) = self.layout_words(layout)? else {
            return Ok(true);
        };
        let outer = self
            .layout_stuck
            .replace(crate::rules::layout::Stuck::default());
        let laid = self.laid(words, type_, &mut Vec::new());
        let stuck = std::mem::replace(&mut self.layout_stuck, outer).unwrap_or_default();
        if laid?.is_some() {
            return Ok(true);
        }
        // Stuck only where what it read waits on a constant.
        if stuck.at.is_empty() {
            return Ok(false);
        }
        for value in stuck.at {
            if !self.waits_on_constant(value)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether a value that is not known waits on a constant of the
    /// definition in work, which each copy gives a value: it is one, or
    /// its head is one (a call through a key, a `match` on one), or it is
    /// a call that does not unfold, a former or a tuple type, and names
    /// one. O(the value).
    fn waits_on_constant(&mut self, value: Value) -> Result<bool, Wrong> {
        Ok(match self.weak_head(value)? {
            Value::Local(local) => self.is_constant(local),
            Value::Neutral(neutral) => {
                let mut at = neutral;
                while let Some(of) = self.state.region.neutrals[at.0].of {
                    at = of;
                }
                match self.state.region.neutrals[at.0].head {
                    Head::Local(local) => self.is_constant(local),
                    Head::Definition(_) | Head::Member(_) => self.names_a_constant(value)?,
                    _ => false,
                }
            }
            // A former at arguments that are not known, as a fixed
            // integer of a sign that is a key, and a tuple type whose
            // fields are.
            Value::Rigid(_) | Value::TupleType(_) => self.names_a_constant(value)?,
            _ => false,
        })
    }

    /// Whether a value names a constant of the definition in work, which
    /// only a copy of it gives a value.
    fn names_a_constant(&mut self, value: Value) -> Result<bool, Wrong> {
        let named = self.locals_named(value)?;
        Ok(named.into_iter().any(|local| self.is_constant(local)))
    }

    /// The walk of one copy: what stops it, none where nothing does. The
    /// copies it demands go on `work`, and the declared functions it
    /// calls on `crossed`.
    fn walk_copy(
        &mut self,
        layout: Option<RigidNode>,
        copy: &Copy,
        work: &mut Vec<Copy>,
        crossed: &mut Vec<Crossed>,
    ) -> Result<Option<CopyFails>, Refusal> {
        let instance = copy.mention.reading();
        // A copy of a declared function is how it crosses there.
        if let Some(Declaration::External { variadic, .. }) =
            self.state
                .declaration(&self.work, copy.mention.global(), Part::Kind)
        {
            return self.crossed_at(layout, copy.mention, &copy.values, variadic, crossed);
        }
        let Some(body) = self.runs(copy.mention)? else {
            return Ok(None);
        };
        let closure = self.state.region.closure(ClosureNode {
            instance,
            term: body,
            environment: Environment::EMPTY,
        });
        // The binders, each at the copy and as declared, where its class
        // may differ.
        let mut telescope = self.telescope_of(closure)?;
        let mut declared = self.telescope_of(closure)?;
        // The declared type, given what the body's binders are given: its
        // result at the copy.
        let stated = self.state.declared_type(&self.work, copy.mention)?;
        let Value::FunctionType(stated) = self.weak_head(stated)? else {
            return Err(Wrong::Malformed.into());
        };
        let mut signature = self.telescope_of(stated)?;
        let mut erased = Vec::new();
        for value in &copy.values {
            let binder = self.next_binder(&telescope)?;
            let type_ = self.parameter(&telescope)?;
            match value {
                Some(value) => {
                    self.give(&mut telescope, *value)?;
                    self.give(&mut signature, *value)?;
                    self.bind(&mut declared)?;
                }
                None => {
                    let held = self.held(binder.mark, type_, Held::Linear)?;
                    let as_declared = self.parameter(&declared)?;
                    let was = self.held(binder.mark, as_declared, Held::Linear)?;
                    let local = self.state.region.local(type_);
                    self.give(&mut telescope, local)?;
                    self.give(&mut signature, local)?;
                    self.bind(&mut declared)?;
                    match held {
                        Held::Ghost | Held::Tracked => {
                            if let Value::Local(local) = local
                                && matches!(was, Held::Linear | Held::Free)
                            {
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
        let result = self.result(&signature)?;
        if matches!(
            self.held(None, result, Held::Linear)?,
            Held::Linear | Held::Free
        ) && let Some(fails) = self.laid_out(layout, result)?
        {
            return Ok(Some(fails));
        }
        let Form::Function { body: inside, .. } = self.state.form(&self.work, instance, body)
        else {
            return Err(Wrong::Malformed.into());
        };
        let mut parts = vec![Part2 {
            term: inside,
            environment: Self::inside(&telescope),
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
        Ok(match self.has_layout(call, type_)? {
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
        erased: &[crate::rules::value::Local],
        parts: &mut Vec<Part2>,
        work: &mut Vec<Copy>,
        crossed: &mut Vec<Crossed>,
    ) -> Result<Option<CopyFails>, Refusal> {
        self.state.step()?;
        let Part2 { term, environment } = part;
        let at = |term| Part2 { term, environment };
        match self.state.form(&self.work, instance, term) {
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
            Form::Projection { value, .. } => parts.push(at(value)),
            Form::Primitive {
                primitive,
                parts: of,
                ..
            } => match primitive {
                Primitive::FieldAddress { .. }
                | Primitive::Cut { .. }
                | Primitive::Mend { .. }
                | Primitive::Viewed { .. } => {
                    parts.extend(of.iter().map(at));
                }
                // The value read for its tag is erased.
                Primitive::Tag => parts.push(at(of.get(0))),
                // The values a view is at are erased.
                Primitive::View => parts.push(at(of.get(0))),
                Primitive::Array { .. } => parts.extend(of.from(1).iter().map(at)),
                Primitive::Sized => {}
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
                    function,
                    &arguments,
                    parts,
                    work,
                    crossed,
                );
            }
            Form::Match {
                scrutinee,
                branches,
                default,
                ..
            } => {
                let arms: Vec<(u32, luminus_terms::Branch)> = branches.iter().collect();
                return self.copy_match(
                    instance,
                    environment,
                    scrutinee,
                    &arms,
                    default,
                    erased,
                    parts,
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
                            value,
                            names: names.len() as u32,
                        },
                        SequenceStatement::Take {
                            value,
                            constructor,
                            names,
                            hypotheses,
                            others,
                            default,
                            ..
                        } => {
                            others_of.push((others.iter().collect(), default));
                            Statement::Take {
                                value,
                                constructor,
                                names: names.len() as u32,
                                hypotheses: hypotheses.len() as u32,
                            }
                        }
                        SequenceStatement::Join {
                            type_, value, ends, ..
                        } => Statement::Join {
                            type_,
                            value,
                            rest: match ends {
                                luminus_terms::Ends::Rest(names) => Some(names.len() as u32),
                                _ => None,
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
                return self.copy_sequence(layout, instance, environment, &sequence, parts);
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
        let closure = self.state.region.closure(ClosureNode {
            instance,
            term: part.term,
            environment: part.environment,
        });
        let mut telescope = self.telescope_of(closure)?;
        while telescope.given() < telescope.count() {
            let mark = self.next_binder(&telescope)?.mark;
            let type_ = self.parameter(&telescope)?;
            if matches!(
                self.held(mark, type_, Held::Linear)?,
                Held::Linear | Held::Free
            ) && let Some(fails) = self.laid_out(layout, type_)?
            {
                return Ok(Some(fails));
            }
            self.bind(&mut telescope)?;
        }
        let Form::Function { body, .. } = self.state.form(&self.work, instance, part.term) else {
            return Err(Wrong::Malformed.into());
        };
        parts.push(Part2 {
            term: body,
            environment: Self::inside(&telescope),
        });
        Ok(None)
    }

    /// A call that runs: each argument of an instance binder computes,
    /// each argument in the program is walked, a definition with instance
    /// binders is a copy demanded, a declared function crosses, and a
    /// call of a function the checker runs computes.
    #[allow(clippy::too_many_arguments)]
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
        if !matches!(
            self.state.form(&self.work, instance, function),
            Form::Mention(..) | Form::Variable(_)
        ) {
            parts.push(at(function));
        }
        let head = self
            .state
            .evaluate(&self.work, instance, function, environment)?;
        let mut values = Vec::with_capacity(arguments.len());
        for &argument in arguments {
            values.push(
                self.state
                    .argument(&self.work, instance, argument, environment)?,
            );
        }
        let mention = self
            .definition_named(head)?
            .or(match self.weak_head(head)? {
                Value::Rigid(rigid) => Some(self.state.region.rigids[rigid.0].mention),
                _ => None,
            });
        let telescope = match self.weak_head(head)? {
            Value::Function(closure) => Some(self.telescope_of(closure)?),
            other => {
                let type_ = match mention {
                    Some(mention) => Some(self.state.declared_type(&self.work, mention)?),
                    None => self.type_of_waiting(other)?,
                };
                match type_ {
                    Some(type_) => match self.telescope(type_) {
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
                let arguments = self.state.run_of(&values);
                let call = self.state.eliminate_value(
                    &self.work,
                    head,
                    crate::rules::value::Elimination::Apply(arguments),
                )?;
                return Ok(self.stuck_at(call, None)?.map(CopyFails::Stuck));
            }
            // A call of an erased or a tracked function is no code.
            Some(Kind::Erased | Kind::Tracked) => return Ok(None),
        }
        for (position, &value) in values.iter().enumerate() {
            if telescope.given() >= telescope.count() {
                break;
            }
            let binder = self.next_binder(&telescope)?;
            let type_ = self.parameter(&telescope)?;
            if binder.constant || self.chosen_at_compile_time(type_)? {
                if let Some(stuck) = self.stuck_at(value, Some(type_))? {
                    return Ok(Some(CopyFails::Stuck(stuck)));
                }
            } else if matches!(
                self.held(binder.mark, type_, Held::Linear)?,
                Held::Linear | Held::Free
            ) {
                parts.push(at(arguments[position]));
            }
            self.give(&mut telescope, value)?;
        }
        let Some(mention) = mention else {
            return Ok(None);
        };
        match self
            .state
            .declaration(&self.work, mention.global(), Part::Kind)
        {
            Some(Declaration::Definition { .. }) => {
                if let Some(copy) = self.demanded(head, &values)? {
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
        let type_ = self.state.declared_type(&self.work, mention)?;
        let Value::FunctionType(closure) = self.weak_head(type_)? else {
            return Ok(None);
        };
        let mut given = self.telescope_of(closure)?;
        let mut declared = self.telescope_of(closure)?;
        for &value in values {
            if given.given() >= given.count() {
                break;
            }
            let mark = self.next_binder(&given)?.mark;
            let at_copy = self.parameter(&given)?;
            let as_declared = self.parameter(&declared)?;
            if !matches!(mark, Some(Class::Ghost | Class::Tracked))
                && self.in_program(as_declared)? != Some(crate::rules::class::Answer::No)
                && self.in_program(at_copy)? == Some(crate::rules::class::Answer::No)
            {
                return Ok(Some(CopyFails::Erases));
            }
            match value {
                Some(value) => self.give(&mut given, value)?,
                None => {
                    self.bind(&mut given)?;
                }
            }
            self.bind(&mut declared)?;
        }
        let Some(call) = layout else {
            return Ok(None);
        };
        let layout = self.state.region.rigid(call);
        let crossing = self.crossing(layout, type_, variadic, Some(values))?;
        let global = mention.global();
        crossed.push(Crossed {
            block: self.state.block_of(global).cloned(),
            member: global.member,
            prototype: crossing.map(|crossing| crossing.prototype),
        });
        Ok(None)
    }

    /// A `match` that runs: a binder the copy erases is looked at by no
    /// `match` of several arms; a scrutinee the copy knows takes its
    /// arm alone, and any other walks every arm.
    #[allow(clippy::too_many_arguments)]
    fn copy_match(
        &mut self,
        instance: Instance,
        environment: Environment,
        scrutinee: Term,
        arms: &[(u32, luminus_terms::Branch)],
        default: Option<luminus_terms::Branch>,
        erased: &[crate::rules::value::Local],
        parts: &mut Vec<Part2>,
    ) -> Result<Option<CopyFails>, Refusal> {
        parts.push(Part2 {
            term: scrutinee,
            environment,
        });
        let value = self
            .state
            .evaluate(&self.work, instance, scrutinee, environment)?;
        let value = self.weak_head(value)?;
        if let Value::Local(local) = value
            && erased.contains(&local)
            && arms.len() + usize::from(default.is_some()) > 1
        {
            return Ok(Some(CopyFails::Erases));
        }
        if let Some((number, arguments)) = self.state.taken(&self.work, value)? {
            let arm = arms
                .iter()
                .find(|(arm, _)| *arm == number)
                .map(|(_, branch)| *branch)
                .or(default);
            if let Some(branch) = arm {
                let form = self.state.branch_form(&self.work, instance, branch);
                let fields = (form.names.len() - form.hypotheses.len()) as u32;
                let parameters = arguments
                    .count
                    .checked_sub(fields)
                    .ok_or(Wrong::Malformed)?;
                let inside = self.state.under_names(
                    &self.work,
                    instance,
                    environment,
                    arguments.start + parameters,
                    form,
                )?;
                parts.push(Part2 {
                    term: form.body,
                    environment: inside,
                });
            }
            return Ok(None);
        }
        let scrutinee_type = self.matched_type(value)?;
        for (number, branch) in arms
            .iter()
            .copied()
            .map(|(n, b)| (Some(n), b))
            .chain(default.map(|b| (None, b)))
        {
            let inside =
                self.under_new_fields(instance, environment, branch, scrutinee_type, number)?;
            let body = self.state.branch_form(&self.work, instance, branch).body;
            parts.push(Part2 {
                term: body,
                environment: inside,
            });
        }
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
        constructor: Option<u32>,
    ) -> Result<Environment, Wrong> {
        let form = self.state.branch_form(&self.work, instance, branch);
        let names = form.names.len();
        let fields = names - form.hypotheses.len();
        if names == 0 {
            return Ok(environment);
        }
        let mut types = Vec::with_capacity(names);
        if let (Some(type_), Some(number)) = (scrutinee_type, constructor)
            && let Value::Rigid(rigid) = self.weak_head(type_)?
        {
            let former = self.state.region.rigids[rigid.0];
            let mentions = self.state.constructor_mentions(&self.work, former.mention);
            if let Some(&mention) = mentions.get(number as usize)
                && let (Some(mut telescope), _) = self.fields_of(former, mention)?
            {
                while telescope.given() < telescope.count() && types.len() < fields {
                    types.push(self.parameter(&telescope)?);
                    self.bind(&mut telescope)?;
                }
            }
        }
        let frame = self.state.region.frame(environment, names);
        let start = self.state.region.frames[frame.0].start;
        for slot in 0..names {
            let type_ = types.get(slot).copied().unwrap_or(Value::sort(None));
            let local = self.state.region.local(type_);
            self.state.region.give(start + slot as u32, local);
        }
        Ok(Environment::of(environment, frame, names as u32))
    }

    /// A sequence that runs, statement by statement: each name it binds
    /// in the program has a layout, a constant computes, a value the copy
    /// knows taken apart goes on with its constructor alone, and every
    /// value bound is walked where it runs.
    fn copy_sequence(
        &mut self,
        layout: Option<RigidNode>,
        instance: Instance,
        environment: Environment,
        sequence: &Sequence<'_>,
        parts: &mut Vec<Part2>,
    ) -> Result<Option<CopyFails>, Refusal> {
        let frame = self
            .state
            .region
            .frame(environment, sequence.slots as usize);
        let start = self.state.region.frames[frame.0].start;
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
                    let type_ = self.state.evaluate(&self.work, instance, type_, inside)?;
                    let bound = self.state.argument(&self.work, instance, value, inside)?;
                    if constant {
                        if let Some(stuck) = self.stuck_at(bound, Some(type_))? {
                            return Ok(Some(CopyFails::Stuck(stuck)));
                        }
                    } else if matches!(
                        self.held(mark, type_, Held::Linear)?,
                        Held::Linear | Held::Free
                    ) {
                        if let Some(fails) = self.laid_out(layout, type_)? {
                            return Ok(Some(fails));
                        }
                        parts.push(here(value));
                    }
                    self.state.region.give(start + given, bound);
                    given += 1;
                }
                Statement::Open { value, names } => {
                    parts.push(here(value));
                    let opened = self.state.argument(&self.work, instance, value, inside)?;
                    for field in 0..names {
                        let projected = self.state.project(&self.work, opened, field)?;
                        self.state.region.give(start + given + field, projected);
                    }
                    given += names;
                }
                Statement::Take {
                    value,
                    constructor,
                    names,
                    hypotheses,
                } => {
                    let (arms, default) = others.next().ok_or(Wrong::Malformed)?;
                    parts.push(here(value));
                    let taken = self.state.evaluate(&self.work, instance, value, inside)?;
                    let taken = self.weak_head(taken)?;
                    let fields = names - hypotheses;
                    match self.state.taken(&self.work, taken)? {
                        Some((number, arguments)) if number == constructor => {
                            let parameters = arguments
                                .count
                                .checked_sub(fields)
                                .ok_or(Wrong::Malformed)?;
                            for field in 0..fields {
                                let value = self
                                    .state
                                    .region
                                    .value(arguments.start + parameters + field)
                                    .ok_or(Wrong::Malformed)?;
                                self.state.region.give(start + given + field, value);
                            }
                            for hypothesis in fields..names {
                                let proof = self.state.region.local(Value::sort(None));
                                self.state.region.give(start + given + hypothesis, proof);
                            }
                            given += names;
                        }
                        // Of another constructor, the sequence is its arm.
                        Some((number, arguments)) => {
                            let arm = arms
                                .iter()
                                .find(|(arm, _)| *arm == number)
                                .map(|(_, branch)| *branch)
                                .or(*default)
                                .ok_or(Wrong::Malformed)?;
                            let form = self.state.branch_form(&self.work, instance, arm);
                            let fields = (form.names.len() - form.hypotheses.len()) as u32;
                            let parameters = arguments
                                .count
                                .checked_sub(fields)
                                .ok_or(Wrong::Malformed)?;
                            let environment = self.state.under_names(
                                &self.work,
                                instance,
                                inside,
                                arguments.start + parameters,
                                form,
                            )?;
                            parts.push(Part2 {
                                term: form.body,
                                environment,
                            });
                            return Ok(None);
                        }
                        None => {
                            let type_ = self.matched_type(taken)?;
                            for &(number, branch) in arms {
                                let environment = self.under_new_fields(
                                    instance,
                                    inside,
                                    branch,
                                    type_,
                                    Some(number),
                                )?;
                                let body =
                                    self.state.branch_form(&self.work, instance, branch).body;
                                parts.push(Part2 {
                                    term: body,
                                    environment,
                                });
                            }
                            if let Some(branch) = default {
                                let environment =
                                    self.under_new_fields(instance, inside, *branch, None, None)?;
                                let body =
                                    self.state.branch_form(&self.work, instance, *branch).body;
                                parts.push(Part2 {
                                    term: body,
                                    environment,
                                });
                            }
                            for slot in 0..names {
                                let local = self.state.region.local(Value::sort(None));
                                self.state.region.give(start + given + slot, local);
                            }
                            given += names;
                        }
                    }
                }
                Statement::Join { type_, value, rest } => {
                    let type_ = self.state.evaluate(&self.work, instance, type_, inside)?;
                    let join = self.state.region.local(type_);
                    self.state.region.give(start + given, join);
                    given += 1;
                    parts.push(Part2 {
                        term: value,
                        environment: Environment::of(environment, frame, given),
                    });
                    // A label: its parameters are names of the rest.
                    if let Some(count) = rest {
                        let mut telescope = match self.telescope(type_) {
                            Ok(telescope) => Some(telescope),
                            Err(Refusal::Wrong(Wrong::Bound(budget))) => {
                                return Err(Wrong::Bound(budget).into());
                            }
                            Err(_) => None,
                        };
                        for slot in 0..count {
                            let type_ = match &mut telescope {
                                Some(telescope) if telescope.given() < telescope.count() => {
                                    let type_ = self.parameter(telescope)?;
                                    self.bind(telescope)?;
                                    type_
                                }
                                _ => Value::sort(None),
                            };
                            let parameter = self.state.region.local(type_);
                            self.state.region.give(start + given + slot, parameter);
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

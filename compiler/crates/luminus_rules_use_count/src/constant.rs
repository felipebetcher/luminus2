//! What the checker computes (`language/values.md`, Constants and keys):
//! the argument of a key at a call that is compiled, the value of a
//! constant of a sequence, and the value of a definition of class `free`
//! at the top level.
//!
//! **Two questions, two places.** Such a part is closed: it mentions no
//! variable of the program. That is read off the log of the count, where
//! each use stands (`log.rs`, `At::Checked`): a variable that is no
//! key, no constant and is not held `ghost`, bound outside the part, is
//! `NotClosed`, and a binding is closed where its value is. This is the
//! modal context of Davies and Pfenning ("A modal analysis of staged
//! computation", JACM 2001): the term of `box M` is typed with the
//! ordinary context emptied, so only the variables of the valid context,
//! here the keys and the constants, occur in it. Then the part computes:
//! its normal form is a value form, or is stuck only at a key or a
//! constant of the definition in work, which each copy of the definition
//! is given (`language/values.md`, Keys). That is asked here, at the
//! replay, where the unknowns the part waited on are solved.
//!
//! **One gate.** Every value the checker computes that the program
//! takes is a constant standing, judged here whole: by class, its type
//! is used once nowhere, so it holds no token, and by form, it is a
//! value form and holds no address of the checker's memory. The values the program takes are the argument of a
//! key at a call that is compiled, a `constant`, the value of a
//! definition at the top level, and the value of a call of a function the
//! checker runs wherever the value leaves the checker's memory, which
//! one predicate says (`log.rs`, `leaves_the_checker`): counted, in code
//! that runs or in a tracked function, and in no computation of the
//! checker. By class, the value is of no type used once; by form, it
//! holds no address of the checker's memory. So no route takes a value across with less judged. Rust
//! holds the same line where a constant's final value is interned: a
//! pointer into memory the evaluation allocated and did not make part of
//! the value is refused there, for every constant, promoted value and
//! static alike (`intern_const_alloc_recursive`); Zig refuses a runtime
//! value that refers to a comptime variable where the value becomes
//! runtime (both recalled, not read).
//!
//! **A path the checker cannot decide** is a `match` on the spine of a
//! value whose subject stops, at a variable or at a call that does not
//! reduce (`StuckAt::Path`). A constant written on one is judged where
//! the paths meet, as any constant is computed: the core keeps no write,
//! a write in a branch being a constant bound there, so the meeting is
//! where the core shows it, a standing of its own (`Computes::Meeting`).
//! Only there is a branch a path: anywhere else no constant was written
//! in it, and the value is stuck where its subject is, as a key given
//! `f()` whose body takes apart a call of an `external` (LUS2029). Zig
//! draws the same line at the store ("store to comptime variable depends
//! on runtime condition", `Sema.zig`, `runtime_index`), relative to where
//! the variable was declared, as a constant bound inside a branch is
//! here. Zig, C++ (`consteval`), Rust
//! (`const` blocks) and D (CTFE) all evaluate a compile-time call in a
//! runtime branch, and so does this: nothing such a call does outlives
//! it. A `match` whose arms agree stops all the same, since it would be
//! their value only by eta for sums, which conversion lacks.
//!
//! **The part stays as written.** The block keeps the part as it is
//! written, and what reads it computes it there. A value form written
//! back in place of the part would copy the bodies of the functions an
//! instance holds into every block that uses it, and would lose what a
//! function value is compared by: the function written in the source and
//! what it captured.
//!
//! **The walk.** A stack of pairs of a value and its type, where the
//! type is known: each is read to its weak head (`Check::weak_head`,
//! which reads a stuck call by the rules of computation and by the
//! equation of an external, `rules_of_computation.rs`), then a constructor gives
//! its parameters and the fields it holds in the program, a tuple its
//! fields, a list its items and a former its arguments, since a type
//! given to a key is compared by them. Before the walk, the class: a
//! value whose type is used once, a token or a value that holds one,
//! stops it (`UsedOnce`, LUS2018), since a constant is copied wherever
//! it is read, and a value whose type is used once by no part holds no
//! token in a part it holds. An address of the checker's memory stops
//! it by its form (`Allocated`, LUS2035). A float literal is a value form
//! as it stands (`floats.rs`), and a vector literal, `splat` or `insert`
//! of `simd.lus` projected to its vector (`Known::VectorLiteral`), where
//! its arguments in the program are. A field of class `ghost` is dropped
//! (`language/values.md`, Value forms). A function, a sort, a function
//! type and a tuple type are value forms as they stand, and so is a call
//! of a static address (`Known::StaticAddress`, a string and `.pointer`
//! of a constant) whose keys are. An address the linker resolves is one
//! too: a call stated `AtOffset` or `Retype` (`at_offset`, `retype`) gives
//! its arguments in the program, and the address of a field inside a
//! value form is one, a symbol and a constant offset.
//!
//! **The budget.** The computation counts steps (`luminus_values`, `state.rs`, `step`):
//! one for each term the machine enters, each head it opens, each
//! operation on numbers it computes and each statement of a sequence it
//! reaches. A part that passes `Limits::steps` is cut short, LUS9005
//! naming the budget, and no answer depends on it. The checker and the
//! rules run the same machine, so they count the same steps.
//!
//! Time: the steps of the computation, bounded by `Limits::steps`, and
//! O(the nodes of the normal form) beside them. Space: the stack, at
//! most the nodes of the normal form.

use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::CheckedForRules;
use luminus_rules_conversion::rules_only::FloatsForRules;
use luminus_rules_conversion::rules_only::KnownForRules;
use luminus_rules_conversion::rules_only::MentionsForRules;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_rules_conversion::rules_only::WalkForRules;
use luminus_terms::{Declaration, Known};
use luminus_values::value::ValueForm;

use crate::faults::StuckAt;
use crate::layer::Counting;
use crate::value::{Elimination, Head, ListItems, Origin, Value};
use luminus_rules_block_in_work::run::Rule;
use luminus_rules_block_in_work::run::Wrong;
use luminus_rules_conversion::class::Held;
use luminus_rules_conversion::layer::Aside;

/// A value to read, and its type where it is known.
type Walked = (Value, Option<Value>);

/// What a `match` takes apart: a neutral, or the head of a spine alone.
#[derive(Clone, Copy)]
enum Subject {
    Node(crate::value::Neutral),
    Head(Head),
}

/// How a part the checker computes is read.
#[derive(Clone, Copy)]
struct Reading {
    /// It is copied wherever it is read, so it is asked of its class.
    copied: bool,
    /// The variables of the program it mentions are erased in it.
    erased: bool,
    /// It is a constant a part wrote, where the paths of the part meet
    /// (`Computes::Meeting`), so a branch on its spine that the checker
    /// does not decide is the path it was written on.
    meets: bool,
}

/// What stops a subject, read off its head.
enum Stops {
    /// Nothing: it is a value form, or each copy computes it.
    Not,
    /// It is the address of a field inside the rigid, which is read on.
    Reads(crate::value::Rigid),
    At(StuckAt),
}

impl<'s> Counting<'_, 's> {
    /// Whether a value is the static cell (`language/values.md`,
    /// `memory.static`), and then whether it is called: a call makes a
    /// cell, and the name alone is the function that makes one. O(1).
    pub(crate) fn static_cell(&self, value: Value) -> Result<Option<bool>, Wrong> {
        let Some(node) = value
            .as_it_stands_or_fault()?
            .member_applied(self.machine.region())
        else {
            return Ok(None);
        };
        Ok(
            (self.machine.known(self.writer, node.global()) == Some(Known::StaticCell))
                .then(|| node.arguments().is_some()),
        )
    }

    /// What stops a constant a part wrote from coming to a value form
    /// where the paths of the part meet: as `stuck_at`, but a branch the
    /// checker does not decide is the path it was written on
    /// (`StuckAt::Path`, LUS2034). Anywhere else a branch stops where its
    /// subject stops, a variable or a call (LUS2029): `f()` whose body
    /// takes apart a call of an `external` is stuck at that call, and no
    /// constant was written in its branches.
    pub(crate) fn stuck_where_paths_meet(
        &mut self,
        value: Value,
        type_: Option<Value>,
    ) -> Rule<Option<StuckAt>> {
        let reading = Reading {
            copied: true,
            erased: false,
            meets: true,
        };
        self.in_checker(|check| check.stuck_in_checker(value, type_, reading))
    }

    /// What stops a part the checker computes, read by its form alone:
    /// the content a cell of static memory starts with, which is held
    /// once and never copied, so its class asks nothing.
    pub(crate) fn stuck_by_form(
        &mut self,
        value: Value,
        type_: Option<Value>,
    ) -> Rule<Option<StuckAt>> {
        let reading = Reading {
            copied: false,
            erased: false,
            meets: false,
        };
        self.in_checker(|check| check.stuck_in_checker(value, type_, reading))
    }

    /// What stops a part the checker computes, read as `reading` says.
    // tidy(as_it_stands): what the checker computes read to a value form: a value that waits on an
    // unknown is stuck there (`StuckAt`)
    // tidy(ends): the parts of a value, each made before the value that holds it, and
    // the value of a local, which never names the local (the occurs check of `unify.rs`); what
    // is computed on the way spends the machine's steps
    fn stuck_in_checker(
        &mut self,
        value: Value,
        type_: Option<Value>,
        reading: Reading,
    ) -> Rule<Option<StuckAt>> {
        // A constant is copied wherever it is read: a value used once,
        // a token among them, would be used again at each read. A value
        // whose type is used once by no part holds no token where it
        // holds a part, so the walk below asks only of forms.
        if reading.copied
            && let Some(type_) = type_
            && matches!(
                self.converting().held(None, type_, Held::Linear)?,
                Held::Linear | Held::Tracked
            )
        {
            return Ok(Some(StuckAt::UsedOnce));
        }
        let mut work = vec![(value, type_)];
        while let Some((value, type_)) = work.pop() {
            let value = self.converting().weak_head(value)?;
            if let Some(node) = value.as_it_stands().application(self.machine.region()) {
                let Some(arguments) = node.arguments() else {
                    continue;
                };
                let constructed = value
                    .as_it_stands()
                    .constructor_applied(self.machine.region());
                let (telescope, parameters) =
                    match self.machine.declaration(self.writer, node.global()) {
                        // A constructor holds its fields; its parameters
                        // are of its type.
                        _ if let Some(constructed) = constructed => {
                            let type_ = self.machine.declared_type(self.writer, node.mention())?;
                            (
                                Some(self.converting().telescope(type_)?),
                                constructed.parameters().count(),
                            )
                        }
                        // A static address is the symbol of the value
                        // its keys give: a value form where they are.
                        Some(Declaration::External { .. })
                            if self.converting().known_name(node.global())
                                == Some(luminus_terms::Known::StaticAddress) =>
                        {
                            (None, arguments.count())
                        }
                        // An address at a constant offset from one that is a
                        // value form is one: its arguments in the program are.
                        Some(Declaration::External { .. })
                            if self.converting().known_name(node.global()).is_some_and(
                                |known| matches!(known, Known::AtOffset | Known::Retype),
                            ) =>
                        {
                            let type_ = self.machine.declared_type(self.writer, node.mention())?;
                            (Some(self.converting().telescope(type_)?), 0)
                        }
                        // A declared function that gives no type has no
                        // equation there: what it gives is not known.
                        Some(Declaration::External { .. }) if !self.gives_a_type(node)? => {
                            return Ok(Some(StuckAt::Call(value)));
                        }
                        // A type is compared by its arguments.
                        _ => (None, arguments.count()),
                    };
                self.held_parts(&mut work, arguments, telescope, parameters)?;
                continue;
            }
            match value.as_it_stands() {
                // A member applied is read above.
                ValueForm::Rigid(_)
                | ValueForm::Constructed(_)
                | ValueForm::Sort(..)
                | ValueForm::FunctionType(_)
                | ValueForm::TupleType(_)
                | ValueForm::Over(_)
                | ValueForm::Function(_) => {}
                ValueForm::Literal(literal) => match self.machine.region()[literal].list() {
                    Some((_, ListItems::Each(items))) => {
                        for at in 0..items.count() {
                            let item = self.machine.region().argument(items, at);
                            work.push((item.ok_or(Wrong::malformed())?, None));
                        }
                    }
                    Some((_, ListItems::Repeated { item, .. })) => work.push((item, None)),
                    None => {}
                },
                ValueForm::Tuple(tuple) => {
                    let fields = self.machine.region()[tuple].fields();
                    let telescope = match type_
                        .map(|type_| self.converting().weak_head(type_))
                        .transpose()?
                        .map(Value::as_it_stands)
                    {
                        Some(ValueForm::TupleType(closure)) => {
                            Some(self.converting().telescope_of(closure)?)
                        }
                        _ => None,
                    };
                    self.held_parts(&mut work, fields, telescope, 0)?;
                }
                ValueForm::Local(local) => match self.machine.opened_local(local) {
                    Some(bound) => work.push((bound, type_)),
                    None => {
                        // An address of the checker's memory is no value
                        // form: it never reaches the program.
                        if matches!(
                            self.machine.region()[local].origin(),
                            crate::value::Origin::Allocated
                        ) {
                            return Ok(Some(StuckAt::Allocated));
                        }
                        if !self.is_constant(local) && !reading.erased {
                            return Ok(Some(StuckAt::Local(local)));
                        }
                    }
                },
                // A float literal is a value form (`floats.rs`).
                ValueForm::Neutral(_) if self.converting().float_literal(value)?.is_some() => {}
                // A vector literal is one where its arguments in the
                // program are: `splat` or `insert` projected to its vector.
                ValueForm::Neutral(_)
                    if let Some((rigid, arguments)) = self.machine.first_of_call(value)
                        && self
                            .machine
                            .known(self.writer, self.machine.region()[rigid].global())
                            == Some(Known::VectorLiteral) =>
                {
                    let mention = self.machine.region()[rigid].mention();
                    let type_ = self.machine.declared_type(self.writer, mention)?;
                    let telescope = self.converting().telescope(type_)?;
                    self.held_parts(&mut work, arguments, Some(telescope), 0)?;
                }
                ValueForm::Neutral(neutral) => {
                    // Where a written constant meets its other paths, a
                    // `match` on its spine whose subject the checker does
                    // not compute is a branch it cannot decide, whatever
                    // stops the subject (`language/values.md`, Constants
                    // that change). Anywhere else the subject stops it.
                    let (subject, branches) = self.lowest_branch(neutral);
                    match self.neutral_stops(subject, reading.erased)? {
                        Stops::Not => {}
                        Stops::Reads(rigid) => work.push((Value::rigid(rigid), None)),
                        Stops::At(StuckAt::Local(_) | StuckAt::Call(_))
                            if branches && reading.meets =>
                        {
                            return Ok(Some(StuckAt::Path(self.subject_value(subject))));
                        }
                        Stops::At(stuck) => return Ok(Some(stuck)),
                    }
                }
                ValueForm::Unknown(_) => return Ok(Some(StuckAt::Unknown)),
                ValueForm::Suspended(_) => {
                    let forced = self.machine.force(self.writer, value)?;
                    work.push((forced, type_));
                }
            }
        }
        Ok(None)
    }

    /// Pushes the parts a value holds in the program: each argument
    /// before `parameters`, which are types, and each field after them
    /// that is not held `ghost` by its binder, read off `telescope` where
    /// the type is known.
    fn held_parts(
        &mut self,
        work: &mut Vec<Walked>,
        parts: crate::value::Arguments,
        mut telescope: Option<luminus_rules_conversion::telescope::Telescope>,
        parameters: u32,
    ) -> Rule<()> {
        for at in 0..parts.count() {
            let part = self
                .machine
                .region()
                .argument(parts, at)
                .ok_or(Wrong::malformed())?;
            let Some(telescope) = telescope
                .as_mut()
                .filter(|telescope| telescope.given() < telescope.count())
            else {
                work.push((part, None));
                continue;
            };
            let mark = self.converting().next_binder(telescope)?.mark;
            let type_ = self.converting().parameter(telescope)?;
            self.converting().give(telescope, part)?;
            if at < parameters {
                work.push((part, None));
            } else if self.converting().held(mark, type_, Held::Linear)? != Held::Ghost {
                work.push((part, Some(type_)));
            }
        }
        Ok(())
    }

    /// Whether every elimination on the spine of a neutral is the address
    /// of a field or a view, the same address (`Elimination::Address`).
    /// O(the spine).
    // tidy(decides spine_step): whether every elimination on the way is the address of a field
    fn fields_of_address(&self, neutral: crate::value::Neutral) -> bool {
        let mut at = neutral;
        loop {
            let node = self.machine.region()[at];
            if !node.elimination().and_then(Elimination::address).is_some() {
                return false;
            }
            match node.of() {
                Some(of) => at = of,
                None => return true,
            }
        }
    }

    /// Whether a declared member gives a type: the result of its type,
    /// under a variable for each binder, is a sort. O(the binders).
    fn gives_a_type(&mut self, node: crate::value::RigidNode) -> Rule<bool> {
        let type_ = self.machine.declared_type(self.writer, node.mention())?;
        Ok(self.converting().chosen_at_compile_time(type_)?
            && self
                .converting()
                .settled_head(type_)?
                .function_type()
                .is_some())
    }

    /// What stops a subject the checker computes, read off its head: a
    /// variable that is no constant, a call that does not unfold and
    /// names more than constants, or nothing, where each copy computes
    /// it (`copies.rs`). Where the variables of the program are `erased`,
    /// one of them stops nothing, and a call that names only constants and
    /// them stops nothing. O(the value, for a call).
    fn neutral_stops(&mut self, subject: Subject, erased: bool) -> Rule<Stops> {
        let (head, elimination) = match subject {
            Subject::Node(neutral) => {
                let node = self.machine.region()[neutral];
                (node.head(), node.elimination())
            }
            Subject::Head(head) => (head, None),
        };
        Ok(match (head, elimination) {
            // The name of a function.
            (Head::Definition { .. } | Head::Join(..), None) => Stops::Not,
            // A call of a join point that does not open: it is
            // `unbounded`, or its list stops it at a variable, which the
            // arguments name.
            (Head::Join(..), Some(_)) => Stops::At(StuckAt::Unknown),
            // A proof, which nothing reads.
            (Head::Ap(_) | Head::Decided(_), _) => Stops::Not,
            // The address of a field inside an address that is a value
            // form: a symbol and a constant offset.
            (Head::Member(rigid), Some(_)) if matches!(subject, Subject::Node(neutral) if self.fields_of_address(neutral)) => {
                Stops::Reads(rigid)
            }
            // A move of tokens, which no constant holds; an array whose
            // count is no closed number, which each copy computes where
            // what it reads is constants of the definition alone.
            (Head::Unopened(_), _) => {
                let value = self.subject_value(subject);
                match self.stuck_only_at_constants(value, erased)? {
                    true => Stops::Not,
                    false => Stops::At(StuckAt::Unknown),
                }
            }
            (Head::Local(local), _) if self.is_constant(local) || erased => Stops::Not,
            (Head::Local(local), _) => Stops::At(StuckAt::Local(local)),
            // A call that does not unfold here, but names constants of
            // the definition and nothing else that varies, is computed
            // in each copy, which gives them values (`copies.rs`).
            (Head::Definition(_) | Head::Member(_), _) => {
                let value = self.subject_value(subject);
                match self.stuck_only_at_constants(value, erased)? {
                    true => Stops::Not,
                    false => Stops::At(StuckAt::Call(value)),
                }
            }
            (Head::Cast(_) | Head::Unknown(_), _) => Stops::At(StuckAt::Unknown),
        })
    }

    /// A subject as a value: its neutral, or its head alone.
    fn subject_value(&mut self, subject: Subject) -> Value {
        match subject {
            Subject::Node(neutral) => Value::neutral(neutral),
            Subject::Head(Head::Local(local)) => Value::local(local),
            Subject::Head(Head::Member(rigid)) => Value::rigid(rigid),
            Subject::Head(head) => self.machine.values().neutral(head, None, None),
        }
    }

    /// The subject of the lowest case on the spine of a neutral, and
    /// whether there is one; the neutral itself where there is none. The
    /// lowest node of a spine holds its head and the first elimination,
    /// so a case there is on the head alone. O(the spine).
    // tidy(decides spine_step): the subject of the lowest `match` on the way, for what stops a
    // constant
    fn lowest_branch(&self, neutral: crate::value::Neutral) -> (Subject, bool) {
        let mut lowest = (Subject::Node(neutral), false);
        let mut at = neutral;
        loop {
            let node = self.machine.region()[at];
            if node.elimination().and_then(Elimination::case).is_some() {
                lowest = match node.of() {
                    Some(of) => (Subject::Node(of), true),
                    None => (Subject::Head(node.head()), true),
                };
            }
            match node.of() {
                Some(of) => at = of,
                None => return lowest,
            }
        }
    }

    /// Whether a call that does not unfold waits only on constants of the
    /// definition in work: it names at least one, and every local it
    /// names is one (`is_constant`). Each copy gives them values and
    /// computes it again (`language/values.md`, Keys). Where the variables
    /// of the program are `erased`, every local it names but an address
    /// of the checker's memory is one of those or a constant. O(the
    /// value).
    fn stuck_only_at_constants(&mut self, value: Value, erased: bool) -> Rule<bool> {
        let named = self.locals_named(value)?;
        Ok(!named.is_empty()
            && named.into_iter().all(|local| {
                self.is_constant(local)
                    || (erased
                        && !matches!(self.machine.region()[local].origin(), Origin::Allocated))
            }))
    }
}

/// What the count reads of the region alone, through a shared borrow:
/// whoever holds the parts reads it so, the check and the view, and a
/// driver through the check, writing nothing. Written once, here.
pub trait CountReads<'s>: luminus_rules_block_in_work::layer::ReadsWork<'s> {
    /// Whether a local is a constant of the definition in work, which each
    /// copy is given: a key, a binder chosen at compile time, a constant
    /// of a sequence, a field a pattern took out of one, or a name bound
    /// to one (`language/values.md`, What is closed). O(the fields and
    /// names it is inside).
    #[must_use]
    // tidy(decides origin_constant): the one answer
    // tidy(as_it_stands): the value a local was taken from, written by the rule that took it, read
    // as the local it is where it is one
    fn is_constant(&self, local: crate::value::Local) -> bool {
        let mut at = local;
        loop {
            let node = self.state().region()[at];
            match (node.origin(), node.value().map(Value::as_it_stands)) {
                (Origin::Constant, _) => return true,
                (Origin::Field { from, .. }, _)
                    if let Some(whole) = from.as_it_stands().local() =>
                {
                    at = whole;
                }
                // A name bound to a constant, as the name a default
                // branch gives what it takes apart, is that constant.
                (_, Some(ValueForm::Local(bound))) => at = bound,
                _ => return false,
            }
        }
    }
}

impl<'s> Counting<'_, 's> {
    /// Whether a value of a type holds a function type with what is
    /// chosen at compile time: the property of the walk of a type
    /// (`holds.rs`, `HoldsChosen`).
    pub(crate) fn holds_chosen(&mut self, type_: Value) -> Rule<bool> {
        self.converting()
            .walk(&mut luminus_rules_conversion::holds::HoldsChosen, type_)
    }

    /// The variables a value names, as written, each once, in the order
    /// they are met. O(the value, each part once, and each variable met
    /// against those named before it).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn locals_named(&mut self, value: Value) -> Result<Vec<crate::value::Local>, Wrong> {
        let mut named = Vec::new();
        let mut sought = |found: luminus_rules_conversion::mentions::Met| {
            if let luminus_rules_conversion::mentions::Met::Local(local) = found
                && !named.contains(&local)
            {
                named.push(local);
            }
            false
        };
        let mut walk = luminus_rules_conversion::mentions::Walk::new(&mut sought);
        self.converting().mentions(&mut walk, value, false)?;
        Ok(named)
    }
}

/// What of this module the layers of the rules above the count run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export it.
/// Each method is written once, in the `impl` below.
pub trait ConstantForRules<'s> {
    /// What stops a part the checker computes from coming to a value
    /// form, of a type where it is known; none where it does, or where it
    /// is stuck only at a constant of the definition in work.
    fn stuck_at(&mut self, value: Value, type_: Option<Value>) -> Rule<Option<StuckAt>>;

    /// What stops a type the checker computes up to the variables of the
    /// program it mentions, which are erased in it, from coming to a value
    /// form: the argument of a `Type` binder or of a binder of a family of
    /// types (`language/values.md`, Keys). A variable of the program, and
    /// what stops only at one, is no stop; none where nothing else stops
    /// it.
    fn stuck_up_to_variables(
        &mut self,
        value: Value,
        type_: Option<Value>,
    ) -> Rule<Option<StuckAt>>;
}

impl<'s> ConstantForRules<'s> for Counting<'_, 's> {
    fn stuck_at(&mut self, value: Value, type_: Option<Value>) -> Rule<Option<StuckAt>> {
        let reading = Reading {
            copied: true,
            erased: false,
            meets: false,
        };
        // What the checker computes runs with its memory.
        self.in_checker(|check| check.stuck_in_checker(value, type_, reading))
    }

    fn stuck_up_to_variables(
        &mut self,
        value: Value,
        type_: Option<Value>,
    ) -> Rule<Option<StuckAt>> {
        let reading = Reading {
            copied: true,
            erased: true,
            meets: false,
        };
        self.in_checker(|check| check.stuck_in_checker(value, type_, reading))
    }
}

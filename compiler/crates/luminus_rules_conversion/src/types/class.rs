//! The class of a type, and how a binder holds its value
//! (`language/theory.md`, Classes, Where marks are written, rule 2 of
//! Rules; `language/syntax.md`, Inductive types).
//!
//! A class is two answers: is a value of the type in the program, and is
//! it used once. Each is yes, no, or not known, and the five classes of
//! the language are the answers that are all known. An answer not known
//! is what the text calls "counts as": a generic body is checked as if it
//! were yes, and an instance may answer no. So there are no class
//! variables, and the class of an applied type is found after
//! substitution, on the value of the type.
//!
//! - A sort is `ghost`. A function type is `free` where the function runs
//!   and `ghost` otherwise, and a proposition where it runs nothing and
//!   its result is one. One that runs is code whatever its result, since
//!   it runs only where a binder is of a type known to be used once: a
//!   value of `function (token: Token) -> P` uses the token by what it
//!   runs, as closing a file and proving it closed does. Read as a proof,
//!   held `ghost`, its value would have no address where it is called,
//!   and a lambda given for it would hold its binders `ghost` and drop
//!   the token (`propositions/function_to_a_proposition.lus`).
//! - A tuple type and a `type` that states no class join their fields,
//!   each as its mark holds it: the whole is in the program where a field
//!   is and used once where a field is. A `type` that is used once and
//!   needs a tag, two of its constructors meeting at some indices, is in
//!   the program (`matching.rs`, `needs_tag`).
//! - A declared type, and a `type` that states its class, have the class
//!   the sort that ends their declared type writes.
//! - Any type that waits, a variable, an applied variable, a projection,
//!   a call that does not reduce, has what the sort that is its type
//!   selects: one rule for all of them.
//! - A `match` that waits keeps each answer its branches share.
//!
//! A recursive `type` is the least class its fields allow: a mention of a
//! type whose class is being found, at arguments that convert, adds
//! nothing. A class found while an outer type was met again is not kept,
//! since it may lack what the outer type adds (the same care as a cycle of
//! a coinductive query, rustc's `rustc_trait_selection`, the provisional
//! results of its solver).
//!
//! **A type that mentions itself at other arguments**, as `Nest(T)`
//! holding a `Nest((T, T))`. The class of a `type` reads an argument that
//! is a type through its class alone: no rule takes a type apart (rule 3
//! of Rules), so a field can hold the argument, give it to a former or
//! write it in a function type, and each of those is read by this module
//! from the class of the argument. So a mention inside its own fields
//! adds nothing either where, at each parameter, the two arguments
//! convert or are two types of one class. That key is used only where
//! the argument above holds, and conversion alone decides otherwise:
//!
//! - both arguments are types, and each answer of both classes is yes or
//!   no. A class with an answer not known is the class of a type that
//!   waits on a variable, and two such types need not have one class at
//!   an instance;
//! - an argument that is no type, a value or a former of a higher kind
//!   (`F: function (T: Type) -> Type`, where a field `F(T)` depends on
//!   `F` itself), is compared by conversion;
//! - the class of an argument that was found while a type around it was
//!   met again is not final, and is not used: a type that reaches its own
//!   former through the argument of another former, as `Tree` holding
//!   `List(List(Tree))`, is expanded as written;
//! - the class of an argument is never asked while another is being
//!   compared, so the comparison nests once;
//! - a mention whose arguments are each a part of the arguments above
//!   it, as `Box(u8)` inside `Box(Box(u8))`, came from those arguments
//!   and not from the fields of the `type`: it is compared by conversion
//!   alone, and so expanded, which ends since its arguments are smaller.
//!   Read by class, the two would be one, and the type would rest on
//!   itself alone and have the least class.
//!
//! So the answer is never more than the walk of every mention gives, and
//! the keys of one `type` are finitely many: at most the classes to the
//! number of its parameters that are types. A chain through arguments
//! that are values, `V(n)` holding `V(.Successor(n))`, is expanded as
//! written and ends by the bound of the check, which refuses: whether the
//! fields of such a chain all share a class is not decidable.
//!
//! The kind of a function type that states none reads two of the
//! answers of its result and of its binders, in the program and used
//! once, and never whether one is a proposition (`counted_class`): a
//! function type has those two by its kind, so a nest of function types
//! costs its levels to write, where asking the whole class at each level
//! cost the square of them.
//!
//! Time: one visit for each type value, kept in a memo of the region; a
//! `type` costs its fields once for each of its applications that is
//! another value, and a cycle of `n` types costs `n` squared the first
//! time. A mention at other arguments costs the classes of those
//! arguments, each kept. Space: one answer for each type value asked.

use crate::rules_only::ConstructorsForRules;
use crate::rules_only::KnownForRules;
use crate::rules_only::QuestionsForRules;
use crate::rules_only::TelescopeForRules;
use crate::rules_only::WalkForRules;
use luminus_terms::{Class, Declaration, Kind, Known, Unknown};
use luminus_values::value::ValueForm;

use crate::layer::{Aside, Converting, Gives};
use crate::types::walk::{Asked, Kept, Part as WalkPart, Property, Shape};
use crate::value::{Arguments, Global, Holding, Local, Origin, RigidNode, Value};
use luminus_rules_block_in_work::layer::Nesting;
use luminus_rules_block_in_work::run::Rule;
use luminus_rules_block_in_work::run::{Refusal, Wrong};

/// One answer of a class.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Answer {
    No,
    /// Not known: yes in a generic body, either at an instance.
    Maybe,
    Yes,
}

/// The class of a type.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct TypeClass {
    pub in_program: Answer,
    pub used_once: Answer,
    /// Whether the type is known to be a proposition.
    pub proposition: bool,
}

impl TypeClass {
    pub const FREE: Self = Self::of(Answer::Yes, Answer::No);
    pub const LINEAR: Self = Self::of(Answer::Yes, Answer::Yes);
    pub const TRACKED: Self = Self::of(Answer::No, Answer::Yes);
    pub const GHOST: Self = Self::of(Answer::No, Answer::No);

    const fn of(in_program: Answer, used_once: Answer) -> Self {
        Self {
            in_program,
            used_once,
            proposition: false,
        }
    }

    /// Whether both answers are known, whatever the type variables stand
    /// for.
    fn known(self) -> bool {
        self.in_program != Answer::Maybe && self.used_once != Answer::Maybe
    }

    /// The class a declaration states in the place of `Type`.
    fn stated(class: Class) -> Self {
        match class {
            Class::Free => Self::FREE,
            Class::Linear => Self::LINEAR,
            Class::Tracked => Self::TRACKED,
            Class::Ghost => Self::GHOST,
            Class::Proposition => Self {
                proposition: true,
                ..Self::GHOST
            },
        }
    }

    /// What is known of a type that waits, from the sort it belongs to.
    fn selected(sort: Option<Class>) -> Self {
        match sort {
            None => Self::of(Answer::Maybe, Answer::Maybe),
            Some(Class::Linear) => Self::of(Answer::Yes, Answer::Maybe),
            Some(Class::Tracked) => Self::of(Answer::No, Answer::Maybe),
            Some(class) => Self::stated(class),
        }
    }

    /// The class of a whole of two parts.
    fn join(self, other: Self) -> Self {
        Self {
            in_program: self.in_program.max(other.in_program),
            used_once: self.used_once.max(other.used_once),
            proposition: self.proposition && other.proposition,
        }
    }

    /// What two branches share.
    fn shared(self, other: Self) -> Self {
        let share = |left, right| if left == right { left } else { Answer::Maybe };
        Self {
            in_program: share(self.in_program, other.in_program),
            used_once: share(self.used_once, other.used_once),
            proposition: self.proposition && other.proposition,
        }
    }

    /// The class a field adds to its whole, under the mark of its binder.
    fn marked(self, mark: Option<Class>) -> Self {
        let class = match mark {
            None | Some(Class::Free | Class::Proposition) => self,
            Some(Class::Ghost) => Self::GHOST,
            Some(Class::Tracked) => Self::of(Answer::No, self.used_once),
            Some(Class::Linear) => Self::of(self.in_program, Answer::Yes),
        };
        // A mark changes how a proof is held, not that it is one.
        Self {
            proposition: self.proposition,
            ..class
        }
    }

    /// Whether the type is known to be used once, as a binder or a result
    /// that decides the kind of a function reads it: a type that counts as
    /// `tracked` is read so.
    #[must_use]
    pub fn known_used_once(self) -> bool {
        self.used_once == Answer::Yes
            || (self.in_program == Answer::No && self.used_once == Answer::Maybe)
    }

    /// Whether the type belongs to a marked sort.
    #[must_use]
    pub fn belongs(self, sort: Class) -> bool {
        match sort {
            Class::Free => self.in_program == Answer::Yes && self.used_once == Answer::No,
            Class::Linear => self.in_program == Answer::Yes,
            Class::Tracked => self.in_program == Answer::No,
            Class::Ghost => self.in_program == Answer::No && self.used_once == Answer::No,
            Class::Proposition => self.proposition,
        }
    }

    /// Whether a mark changes how a value of the type is held at some
    /// instance: it holds the value otherwise than the class does, or
    /// the type cannot have it. `ghost Natural` and `free u64` change
    /// nothing; `ghost T` with `T: Type` does.
    #[must_use]
    pub fn changed_by(self, mark: Class) -> bool {
        let marked = self.marked(Some(mark));
        (marked.in_program, marked.used_once) != (self.in_program, self.used_once)
            || matches!(
                self.refuses(mark),
                Some(luminus_rules_block_in_work::run::FaultKind::MarkDoesNotFit)
            )
    }

    /// Why a mark does not stand on a type of this class; none where it
    /// does.
    #[must_use]
    pub fn refuses(self, mark: Class) -> Option<luminus_rules_block_in_work::run::FaultKind> {
        use luminus_rules_block_in_work::run::FaultKind;
        let known_free = self.in_program == Answer::Yes && self.used_once == Answer::No;
        match mark {
            Class::Free if !known_free => Some(FaultKind::MarkDoesNotFit),
            Class::Linear if self.in_program == Answer::No => Some(FaultKind::MarkDoesNotFit),
            Class::Proposition if !self.proposition => Some(FaultKind::MarkDoesNotFit),
            Class::Tracked if known_free => Some(FaultKind::TrackedOnFree),
            Class::Free | Class::Linear | Class::Tracked | Class::Ghost | Class::Proposition => {
                None
            }
        }
    }
}

/// How a binder holds its value.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Held {
    /// In the program, used any number of times.
    Free,
    /// In the program, used once.
    Linear,
    /// Out of the program, used once.
    Tracked,
    /// Only mentioned: neither in the program nor counted.
    Ghost,
}

impl Held {
    /// How a binder of a class holds its value under a mark.
    fn of(mark: Option<Class>, class: TypeClass) -> Self {
        let once = class.used_once != Answer::No;
        match mark {
            Some(Class::Ghost) => Self::Ghost,
            Some(Class::Tracked) if once => Self::Tracked,
            Some(Class::Tracked) => Self::Ghost,
            Some(Class::Linear) => Self::Linear,
            Some(Class::Free) => Self::Free,
            None | Some(Class::Proposition) => match (class.in_program != Answer::No, once) {
                (true, true) => Self::Linear,
                (true, false) => Self::Free,
                (false, true) => Self::Tracked,
                (false, false) => Self::Ghost,
            },
        }
    }

    /// How a field held so is held in a value held at `self`
    /// (`language/syntax.md`, Taking a value apart).
    #[must_use]
    fn holds(self, field: Self) -> Self {
        match (self, field) {
            (Self::Ghost, _) | (Self::Tracked, Self::Free) => Self::Ghost,
            (Self::Tracked, Self::Linear) => Self::Tracked,
            (_, field) => field,
        }
    }

    /// Whether the value is counted, with a count that must be 1.
    #[must_use]
    pub fn once(self) -> bool {
        matches!(self, Self::Linear | Self::Tracked)
    }
}

/// Whether two marks hold a value of a type of this class alike at every
/// instance, at each class an answer not known may come to, and the type
/// can have both.
fn held_alike(left: Option<Class>, right: Option<Class>, class: TypeClass) -> bool {
    let fits = |mark: Option<Class>| {
        mark.and_then(|mark| class.refuses(mark))
            != Some(luminus_rules_block_in_work::run::FaultKind::MarkDoesNotFit)
    };
    if !fits(left) || !fits(right) {
        return false;
    }
    let either = |answer| match answer {
        Answer::Maybe => [Answer::No, Answer::Yes],
        known @ (Answer::No | Answer::Yes) => [known, known],
    };
    either(class.in_program).into_iter().all(|in_program| {
        either(class.used_once).into_iter().all(|used_once| {
            let class = TypeClass::of(in_program, used_once);
            Held::of(left, class) == Held::of(right, class)
        })
    })
}

/// An answer that read a class, and whether it is final: one that read a
/// `type` of the block in work that lacks constructors, or a kind that is
/// the least so far, may be another once the block is whole.
#[derive(Debug)]
#[must_use]
pub enum Answered<T> {
    Final(T),
    NotFinal(T),
}

impl<T> Answered<T> {
    /// The answer, final or not.
    pub fn value(self) -> T {
        match self {
            Self::Final(value) | Self::NotFinal(value) => value,
        }
    }

    #[must_use]
    pub fn is_final(&self) -> bool {
        matches!(self, Self::Final(_))
    }
}

/// A binder of a function type: its position, and its type.
type BinderAt = (usize, Value);

impl<'s> Converting<'_, 's> {
    /// Whether two binders, of two types that may differ, are apart by
    /// their marks: both classes known, and the two marks hold the values
    /// otherwise. None where a class is not known or waits.
    ///
    /// # Errors
    ///
    /// What the classes refuse but an unknown they wait on.
    pub(super) fn marks_apart(
        &mut self,
        left: (Option<Class>, Value),
        right: (Option<Class>, Value),
    ) -> Result<Option<bool>, Wrong> {
        if left.0 == right.0 {
            return Ok(Some(false));
        }
        let class = |check: &mut Self, type_| match check.class_of(type_) {
            Ok(class) => Ok(Some(class)),
            Err(Refusal::Stuck(_)) => Ok(None),
            Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => Err(wrong),
        };
        let (Some(one), Some(other)) = (class(self, left.1)?, class(self, right.1)?) else {
            return Ok(None);
        };
        Ok((one.known() && other.known())
            .then(|| Held::of(left.0, one) != Held::of(right.0, other)))
    }

    /// The class of a type: the property of the walk of a type
    /// (`walk.rs`, `ClassOf`).
    ///
    /// # Errors
    ///
    /// The unknown the type waits on, `NotAType` for what is no type, and
    /// the bound of the check.
    pub fn class_of(&mut self, type_: Value) -> Rule<TypeClass> {
        self.walk(&mut ClassOf { least: false }, type_)
    }

    /// The class of an `Array(T, n)`, which is that of `T`, and `free` at
    /// a length that is zero (`language/memory.md`, Arrays): its
    /// declaration states `linear Type`, the most a declared former can
    /// say. None for any other type.
    fn array_class(&mut self, node: crate::value::RigidNode) -> Rule<Option<TypeClass>> {
        if !matches!(
            self.known_name(node.global()),
            Some(Known::Former {
                table: Some(luminus_terms::Table::Array),
                ..
            })
        ) {
            return Ok(None);
        }
        let Some(arguments) = node.arguments().filter(|arguments| arguments.count() == 2) else {
            return Ok(None);
        };
        let held = self
            .machine
            .region()
            .argument(arguments, 0)
            .ok_or(Wrong::malformed())?;
        let length = self
            .machine
            .region()
            .argument(arguments, 1)
            .ok_or(Wrong::malformed())?;
        if self
            .closed_natural(length)?
            .is_some_and(|words| words.is_empty())
        {
            return Ok(Some(TypeClass::FREE));
        }
        Ok(Some(self.class_of(held)?))
    }

    /// Whether a type is known to be a proposition, asked of the result
    /// of a function type: a `type` answers by the class it states alone,
    /// so that the class of a function type never reads the fields of a
    /// `type` that may not be whole yet.
    // tidy(as_it_stands): a type after weak head: a `type` answers by the class it states, and
    // every other head by `class_of`, the rule, which waits on an unknown
    fn known_proposition(&mut self, type_: Value) -> Rule<bool> {
        match self.weak_head(type_)?.as_it_stands() {
            ValueForm::Rigid(rigid) => {
                let node = self.machine.region()[rigid];
                Ok(self.stated_class(node)? == Some(Class::Proposition))
            }
            other @ (ValueForm::Sort(..)
            | ValueForm::Constructed(_)
            | ValueForm::FunctionType(_)
            | ValueForm::Function(_)
            | ValueForm::TupleType(_)
            | ValueForm::Tuple(_)
            | ValueForm::Local(_)
            | ValueForm::Unknown(_)
            | ValueForm::Neutral(_)
            | ValueForm::Suspended(_)
            | ValueForm::Over(_)
            | ValueForm::Literal(_)) => Ok(self.class_of(Value::from(other))?.proposition),
        }
    }

    /// What is known of a type that waits: what the sort that is its type
    /// selects.
    // tidy(decides type_of_waiting): the sort of a type that waits
    fn selected_class(&mut self, type_: Value) -> Rule<TypeClass> {
        let Some(sort) = self.type_of_waiting(type_)? else {
            // A type that waits on an unknown waits on it here too.
            self.settled_head(type_)?;
            return Err(Wrong::NotAType.into());
        };
        match self.settled_head(sort)?.sort_parts() {
            Some((class, _)) => Ok(TypeClass::selected(class)),
            None => Err(Wrong::NotAType.into()),
        }
    }

    /// The class the sort that ends the declared type of a member writes,
    /// where the member is applied to all it takes.
    pub(super) fn stated_class(&mut self, node: RigidNode) -> Rule<Option<Class>> {
        let declared = self.machine.declared_type(self.writer, node.mention())?;
        let result = match node.arguments() {
            None => declared,
            Some(arguments) => {
                let mut telescope = self.telescope(declared)?;
                for position in 0..arguments.count() {
                    let argument = self.machine.region().argument(arguments, position);
                    self.give(&mut telescope, argument.ok_or(Wrong::malformed())?)?;
                }
                self.result(&telescope)?
            }
        };
        match self.settled_head(result)?.sort_parts() {
            Some((class, _)) => Ok(class),
            None => Err(Wrong::NotAType.into()),
        }
    }

    /// The class the fields of a `type` give it, at its arguments,
    /// whatever class it states.
    fn class_by_fields(&mut self, node: RigidNode) -> Rule<TypeClass> {
        self.walk_former(&mut ClassOf { least: false }, node)
    }

    /// Whether the first `count` arguments of two runs convert.
    pub(super) fn same_arguments(
        &mut self,
        left: Arguments,
        right: Arguments,
        count: u32,
    ) -> Result<bool, Wrong> {
        if left.count().min(count) != right.count().min(count) {
            return Ok(false);
        }
        for position in 0..left.count().min(count) {
            let one = self.machine.region().argument(left, position);
            let other = self.machine.region().argument(right, position);
            let (one, other) = (
                one.ok_or(Wrong::malformed())?,
                other.ok_or(Wrong::malformed())?,
            );
            if !self.conversion(one, other)?.is_equal() {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The class a value held `tracked` is read at: a `ghost type` is read
    /// by its fields there, which may hold a token.
    // tidy(as_it_stands): a type handed to the walk, whose shape of a type that waits
    // (`Shape::Unknown`) each property answers
    fn class_under_tracked(&mut self, type_: Value) -> Rule<TypeClass> {
        let weak = self.weak_head(type_)?;
        // A type not known yet is read by the walk, whose class answers it.
        if let Some(node) = weak.as_it_stands().member_applied(self.machine.region())
            && self.stated_class(node)? == Some(Class::Ghost)
            && let Some(_) = self
                .machine
                .declaration(self.writer, node.global())
                .and_then(Declaration::former)
        {
            return self.nested(|check| check.class_by_fields(node));
        }
        self.class_of(weak)
    }

    /// How a binder of a type holds its value, under its mark, inside a
    /// value held at `inside`: `Linear` for a binder that stands alone.
    ///
    /// # Errors
    ///
    /// What `class_of` refuses.
    pub fn held(&mut self, mark: Option<Class>, type_: Value, inside: Held) -> Rule<Held> {
        self.held_by(mark, type_, inside, |_, mark| mark)
    }

    /// How an argument given to a binder of a callee is held, as `held`,
    /// where a `linear` mark on a type known out of the program, which the
    /// call refuses at this instance (`InProgram`, LUS2019), holds
    /// nothing: the argument is held as its type holds it, since a binder
    /// whose type reads a binder that failed is not checked
    /// (`language/errors.md`, What a run reports). A mark a declaration
    /// was refused stays: its declared type is kept, and calls are
    /// checked against it.
    ///
    /// # Errors
    ///
    /// What `class_of` refuses.
    pub fn held_given(&mut self, mark: Option<Class>, type_: Value, inside: Held) -> Rule<Held> {
        self.held_by(mark, type_, inside, |class, mark| {
            mark.filter(|&mark| !(mark == Class::Linear && class.in_program == Answer::No))
        })
    }

    /// `held`, the mark read against the class by `read`.
    fn held_by(
        &mut self,
        mark: Option<Class>,
        type_: Value,
        inside: Held,
        read: impl FnOnce(TypeClass, Option<Class>) -> Option<Class>,
    ) -> Rule<Held> {
        if mark == Some(Class::Ghost) || inside == Held::Ghost {
            return Ok(Held::Ghost);
        }
        let class = if mark == Some(Class::Tracked) || inside == Held::Tracked {
            self.class_under_tracked(type_)?
        } else {
            self.class_of(type_)?
        };
        Ok(inside.holds(Held::of(read(class, mark), class)))
    }

    /// How a local is held where it is bound: by the mark of its binder,
    /// inside the value it is a field of where a `match` or a statement
    /// took it out of a variable (`language/syntax.md`, Taking a value
    /// apart). A local no rule bound, and a constant, are held as their
    /// type says. O(the variables from the outermost it is a field of).
    ///
    /// # Errors
    ///
    /// What `class_of` refuses.
    // tidy(decides origin_constant): the class a local is held at
    pub fn held_local(&mut self, local: Local) -> Rule<Held> {
        let mut chain = vec![local];
        while let Some(from) = self.machine.region()[chain[chain.len() - 1]]
            .origin()
            .taken_from()
            .map(|value| value.as_it_stands_or_fault())
            .transpose()?
            .and_then(|from| from.local())
        {
            if chain.contains(&from) {
                break;
            }
            chain.push(from);
        }
        // How the value around is held, or the unknown that waits on.
        // Where it waits, a field is held as every way the value may be
        // held holds it (`language/syntax.md`, Taking a value apart): the
        // value has the field, so it is used once where the field is
        // (`language/theory.md`, The class), and is no `ghost` by its
        // class; a field `tracked` is then held `tracked`, and one `ghost`
        // `ghost`, whatever the value comes to. Any other waits with it.
        let mut held: Result<Held, Unknown> = Ok(Held::Linear);
        for &local in chain.iter().rev() {
            let node = self.machine.region()[local];
            let (mark, tracked) = match node.origin() {
                Origin::Bound(Holding::Erased)
                | Origin::Field {
                    holding: Holding::Erased,
                    ..
                } => {
                    held = Ok(Held::Ghost);
                    continue;
                }
                Origin::Bound(Holding::Held { mark, tracked })
                | Origin::Field {
                    holding: Holding::Held { mark, tracked },
                    ..
                } => (mark, tracked),
                Origin::Made | Origin::Constant | Origin::Allocated | Origin::Join { .. } => {
                    (None, false)
                }
            };
            held = match held {
                Ok(around) => {
                    let inside = if tracked && around != Held::Ghost {
                        Held::Tracked
                    } else {
                        around
                    };
                    match self.held(mark, node.type_(), inside) {
                        Ok(held) => Ok(held),
                        Err(Refusal::Stuck(unknown)) => Err(unknown),
                        Err(refusal) => return Err(refusal),
                    }
                }
                Err(unknown) => {
                    let inside = if tracked { Held::Tracked } else { Held::Linear };
                    match self.held(mark, node.type_(), inside)? {
                        own @ (Held::Tracked | Held::Ghost) => Ok(own),
                        Held::Free | Held::Linear => Err(unknown),
                    }
                }
            };
        }
        held.map_err(Refusal::Stuck)
    }

    /// Whether a type is of class `ghost` at its declaration: a tuple type
    /// as it stands, and a `type` with each parameter a variable, so that
    /// `Option` is counted at every `Option(T)`. The entries of a
    /// constructor or of a tuple of such a type go by position, as those
    /// of an erased function do (`language/syntax.md`, Application). A
    /// `type` that is still being declared is not known to be `ghost`.
    /// O(the parameters), beside the class.
    ///
    /// # Errors
    ///
    /// What `class_of` refuses.
    pub fn declared_erased(&mut self, type_: Value) -> Rule<bool> {
        let settled = self.settled_head(type_)?;
        let mut type_ = settled.value();
        if let Some(former) = settled.member_applied(self.machine.region()) {
            let declared = self.machine.declared_type(self.writer, former.mention())?;
            if let Some(closure) = self.settled_head(declared)?.function_type() {
                let mut telescope = self.telescope_of(closure)?;
                self.open_binders(&mut telescope)?;
                let arguments = Some(self.given(&telescope));
                type_ = self.machine.member_at(self.writer, former.at(arguments))?;
            }
        }
        match self.class_of(type_) {
            Ok(class) => Ok(class.in_program == Answer::No && class.used_once == Answer::No),
            Err(Refusal::Wrong(Wrong::Undeclared)) => Ok(false),
            Err(refusal) => Err(refusal),
        }
    }

    /// The two answers of the class of a type that the count reads:
    /// whether a value of it is in the program, and whether it is used
    /// once. A function type has them by its kind, in O(1): whether it
    /// is a proposition too is read off its last result, which costs
    /// its nesting, so a walk that asks at each level of a nest of
    /// function types asks only this. `least` says whether a `type` that
    /// lacks constructors is read at the least class, as a kind found from
    /// below reads it (`luminus_rules_use_count`, `log/counting.rs`, `kind_judged`).
    ///
    /// # Errors
    ///
    /// As `class_of`.
    // tidy(as_it_stands): a type handed to the walk, whose shape of a type that waits
    // (`Shape::Unknown`) each property answers
    fn counted_class(&mut self, type_: Value, least: bool) -> Rule<TypeClass> {
        let type_ = self.weak_head(type_)?;
        // A type not known yet is read by the walk, whose class answers it.
        let Some(closure) = type_.as_it_stands().function_type() else {
            return self.walk(&mut ClassOf { least }, type_);
        };
        let node = self.machine.region()[closure];
        Ok(kind_class(self.kind_of_class(node)?))
    }

    /// The binders of a function type that write `= _` and that no call
    /// can find (`language/syntax.md`, Defaults): the result is no type,
    /// no later binder and no result mentions the binder, so no
    /// unification fixes it, and no stage answers for its type, which
    /// has no one value, is no proposition and no fact, and is no token.
    /// A key is given at each call that is compiled, and a type whose
    /// head is a variable is what each call makes it. Each is given with
    /// its type, which a stage of whoever proposes the block may answer
    /// for, as the table of instances does: that is its to read after. A
    /// binder whose type waits on an unknown is none of them. O(the
    /// binders squared in the worst case, each a read of a type).
    ///
    /// # Errors
    ///
    /// `NotAFunction`, and the bound of the check.
    pub fn defaults_no_call_finds(&mut self, function_type: Value) -> Rule<Vec<BinderAt>> {
        let mut telescope = self.telescope(function_type)?;
        let signs = self.signature(&telescope)?;
        let closure = self.machine.region()[telescope.closure()];
        let given = telescope.given() as usize;
        let mut binders = Vec::new();
        while telescope.given() < telescope.count() {
            let type_ = self.parameter(&telescope)?;
            let variable = self.machine.values().local(type_);
            self.give(&mut telescope, variable)?;
            binders.push((variable, type_));
        }
        let result = self.result(&telescope)?;
        if self.settled_head(result)?.sort_parts().is_some() {
            return Ok(Vec::new());
        }
        let mut none = Vec::new();
        for (position, &(variable, type_)) in binders.iter().enumerate() {
            let sign = &signs[given + position];
            if sign.asked != crate::types::goals::Asked::Found {
                continue;
            }
            // A binder that runs takes no default, and a token is found
            // by the search: only a binder held erased is asked.
            // A type whose head is a variable is what the value of that
            // variable makes it, at each call: an `Owes` of a trait is
            // `Unit` at one instance and a fact at another.
            let open = match self.weak_head(type_)?.blocking() {
                luminus_values::value::Blocking::OnAVariable(
                    luminus_values::value::StuckOn::Local(_),
                ) => true,
                luminus_values::value::Blocking::OnAVariable(
                    luminus_values::value::StuckOn::Neutral(neutral),
                ) => self.machine.region()[neutral].head().local().is_some(),
                luminus_values::value::Blocking::Whole
                | luminus_values::value::Blocking::OnAnUnknown
                | luminus_values::value::Blocking::Suspended => false,
            };
            // A key is given at each call that is compiled.
            let key = self
                .machine
                .binder(self.writer, closure, given + position)?
                .constant;
            let answered = open
                || key
                || !matches!(self.one_value(type_), Ok(None))
                || !matches!(self.found_in_scope(type_), Ok(false))
                || !matches!(self.held(sign.mark, type_, Held::Linear), Ok(Held::Ghost));
            let local = variable;
            if answered {
                continue;
            }
            let mut mentioned = self.names_local(result, local)?;
            for &(_, later) in &binders[position + 1..] {
                if mentioned {
                    break;
                }
                mentioned = self.names_local(later, local)?;
            }
            if !mentioned {
                none.push((position, type_));
            }
        }
        Ok(none)
    }

    /// Whether a function type takes or gives a value used once: the
    /// function runs or is tracked, and a binder or the result is declared
    /// of a type known to be used once, or a binder is written `tracked`
    /// (rule 6 of Rules). A function of such a type is an action. O(the
    /// binders).
    ///
    /// # Errors
    ///
    /// `NotAFunction`, and what `class_of` refuses.
    pub fn takes_or_gives_used_once(&mut self, function_type: Value) -> Rule<bool> {
        let mut telescope = self.telescope(function_type)?;
        if self.telescope_kind(&telescope)? == Kind::Erased {
            return Ok(false);
        }
        let used_once = self.over_binders(&mut telescope, |check, telescope, type_| {
            let mark = check.next_binder(telescope)?.mark;
            Ok::<_, Refusal>(
                match mark == Some(Class::Tracked)
                    || check.class_of(type_)?.marked(mark).known_used_once()
                {
                    true => Gives::Stops(()),
                    false => Gives::Variable,
                },
            )
        })?;
        if used_once.is_some() {
            return Ok(true);
        }
        let result = self.result(&telescope)?;
        Ok(self.class_of(result)?.known_used_once())
    }
}

/// The class of a function type of a kind: one that runs is a value of
/// the program held `free`; an erased or tracked one, and one the
/// checker runs, which has no code, is `ghost`.
fn kind_class(kind: Kind) -> TypeClass {
    match kind {
        Kind::Runs => TypeClass::FREE,
        Kind::Erased | Kind::Tracked | Kind::Checked => TypeClass::GHOST,
    }
}

/// The class of a type, read by the walk of a type (`walk.rs`): the
/// least the parts allow, a field read as its mark holds it.
struct ClassOf {
    /// Whether a `type` that lacks constructors is read at the least
    /// class, for a kind found from below.
    least: bool,
}

impl<'s> Property<'s> for ClassOf {
    type Answer = TypeClass;

    fn asked(&self) -> Asked {
        Asked::Class
    }

    fn assumed(&self) -> TypeClass {
        TypeClass::GHOST
    }

    // A tuple type of propositions is one.
    fn start(&self, shape: Shape) -> TypeClass {
        match shape {
            Shape::Tuple(_) => TypeClass {
                proposition: true,
                ..TypeClass::GHOST
            },
            Shape::Sort
            | Shape::Function(_)
            | Shape::Row
            | Shape::Former(_)
            | Shape::Declared(..)
            | Shape::Ahead(_)
            | Shape::Branches(_)
            | Shape::Waiting
            | Shape::Unknown(_) => TypeClass::GHOST,
        }
    }

    fn leaf(
        &mut self,
        check: &mut Converting<'_, 's>,
        type_: Value,
        shape: Shape,
    ) -> Rule<Option<TypeClass>> {
        match shape {
            Shape::Unknown(unknown) => Err(Refusal::Stuck(unknown)),
            Shape::Sort => Ok(Some(TypeClass::GHOST)),
            Shape::Function(closure) => {
                let node = check.machine.region()[closure];
                let kind = check.kind_of_class(node)?;
                // A function that runs is code, of class `free`, whatever
                // its result: its value is an address, and a value used
                // once it takes is used by what it runs. Only one that
                // runs nothing can be a proof (rule 4 of Rules).
                if kind == Kind::Runs {
                    return Ok(Some(TypeClass::FREE));
                }
                // A function type to a proposition is then a proposition.
                let mut telescope = check.telescope_of(closure)?;
                check.open_binders(&mut telescope)?;
                let result = check.result(&telescope)?;
                let proposition = match check.known_proposition(result) {
                    Ok(proposition) => proposition,
                    Err(Refusal::Stuck(_)) => false,
                    Err(wrong) => return Err(wrong),
                };
                Ok(Some(TypeClass {
                    proposition,
                    ..kind_class(kind)
                }))
            }
            // A row type is a function type to an equality.
            Shape::Row => Ok(Some(TypeClass {
                proposition: true,
                ..TypeClass::GHOST
            })),
            Shape::Tuple(_) => Ok(None),
            Shape::Former(node) | Shape::Declared(node, _) | Shape::Ahead(node) => {
                if let Some(class) = check.array_class(node)? {
                    return Ok(Some(class));
                }
                if let Some(class) = check.stated_class(node)? {
                    return Ok(Some(TypeClass::stated(class)));
                }
                match shape {
                    Shape::Former(_) => Ok(None),
                    // A declared type that writes bare `Type` is refused
                    // where it is declared; until then nothing is known of
                    // it. A `type` declared ahead has its class with its
                    // constructors.
                    Shape::Sort
                    | Shape::Function(_)
                    | Shape::Row
                    | Shape::Tuple(_)
                    | Shape::Declared(..)
                    | Shape::Ahead(_)
                    | Shape::Branches(_)
                    | Shape::Waiting
                    | Shape::Unknown(_) => {
                        let own = check.known_by_type_alone(node.global());
                        Ok(Some(if own && self.least {
                            TypeClass::GHOST
                        } else {
                            TypeClass::selected(None)
                        }))
                    }
                }
            }
            Shape::Branches(_) => Ok(None),
            Shape::Waiting => Ok(Some(check.selected_class(type_)?)),
        }
    }

    // The class reads the fields of a `type` and of a tuple type; a
    // declared former has the class its declaration states.
    fn enters(&self, part: &WalkPart) -> bool {
        part.polarity == luminus_terms::Polarity::Contained && part.variable.is_some()
    }

    // A field held `tracked` reads a `ghost type` by its fields, as a
    // binder held so does (`held`).
    fn part(&mut self, check: &mut Converting<'_, 's>, part: &WalkPart) -> Rule<TypeClass> {
        let read = if part.mark == Some(Class::Tracked) {
            check.class_under_tracked(part.type_)?
        } else {
            check.walk(self, part.type_)?
        };
        Ok(read.marked(part.mark))
    }

    fn join(&self, whole: TypeClass, part: TypeClass) -> TypeClass {
        whole.join(part)
    }

    fn across(&self, one: TypeClass, other: TypeClass) -> TypeClass {
        one.shared(other)
    }

    fn settled(&self, _: TypeClass) -> bool {
        false
    }

    // A `type` that is used once and needs a tag is in the program.
    fn of_former(
        &mut self,
        check: &mut Converting<'_, 's>,
        node: RigidNode,
        mut class: TypeClass,
    ) -> Rule<TypeClass> {
        if check.needs_tag(node.global())? {
            class.in_program = class.in_program.max(class.used_once);
        }
        Ok(class)
    }

    fn kept(&self, class: TypeClass) -> Option<Kept> {
        Some(Kept::Class(class))
    }

    fn unkept(&self, kept: Kept, _: Value) -> Option<TypeClass> {
        match kept {
            Kept::Class(class) => Some(class),
            Kept::Holds(_) | Kept::Built(_) => None,
        }
    }

    // A class with an answer not known is that of a type that waits on a
    // variable, and two such types need not have one class at an
    // instance.
    fn by_answer(&self, class: TypeClass) -> bool {
        class.in_program != Answer::Maybe && class.used_once != Answer::Maybe
    }
}

/// What of `class.rs` the layers of the rules above conversion run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export
/// it. Each method is written once, in the `impl` below.
pub trait ClassForRules<'s> {
    /// Whether two binders of one type, marked `left` and `right`, are
    /// one binder (`language/theory.md`, The class: a function type
    /// carries the marks of its binders): the same mark, or two that hold
    /// the value alike at every instance of the class. So `(b: free u64)`
    /// is `(b: u64)`, `(x: tracked T)` with `T: tracked Type` is `(x: T)`,
    /// and `(x: linear T)` with `T: Type` is not.
    ///
    /// # Errors
    ///
    /// What the class refuses, and the unknown it waits on.
    fn marks_one(
        &mut self,
        left: Option<Class>,
        right: Option<Class>,
        type_: Value,
    ) -> Result<bool, Refusal>;
    /// Whether a field of a `type` is used once, at variables for its
    /// parameters: those `parameters` gave.
    fn fields_used_once(
        &mut self,
        former: Global,
        parameters: Option<&crate::types::telescope::Telescope>,
    ) -> Rule<bool>;
    /// The kind of a function type that states none: erased where its
    /// result is a type, or is `ghost` with no binder declared of a type
    /// known to be used once, and one that runs otherwise. A function
    /// with no `->` states that it runs.
    ///
    /// `least` says whether a `type` that lacks constructors is read at
    /// the least class (`counted_class`).
    fn kind_found(
        &mut self,
        binders: &[(Option<Class>, Value)],
        result: Value,
        least: bool,
    ) -> Rule<Kind>;
    /// Whether a value of a type is in the program; none where its class
    /// waits on an unknown, which a comparison that asked waits on.
    ///
    /// # Errors
    ///
    /// What the class refuses but a wait, and the bound of the check.
    fn in_program(&mut self, type_: Value) -> Result<Option<Answer>, Wrong>;
}

impl<'s> ClassForRules<'s> for Converting<'_, 's> {
    fn in_program(&mut self, type_: Value) -> Result<Option<Answer>, Wrong> {
        match self.class_of(type_) {
            Ok(class) => Ok(Some(class.in_program)),
            Err(Refusal::Stuck(_)) => Ok(None),
            Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => Err(wrong),
        }
    }

    fn marks_one(
        &mut self,
        left: Option<Class>,
        right: Option<Class>,
        type_: Value,
    ) -> Result<bool, Refusal> {
        if left == right {
            return Ok(true);
        }
        Ok(held_alike(left, right, self.class_of(type_)?))
    }

    fn fields_used_once(
        &mut self,
        former: Global,
        parameters: Option<&crate::types::telescope::Telescope>,
    ) -> Rule<bool> {
        let mention = self.machine.by_rule(former)?;
        let arguments = parameters.map(|telescope| self.given(telescope));
        let class = self.class_by_fields(RigidNode::new(mention, arguments))?;
        Ok(class.used_once != Answer::No)
    }

    // tidy(as_it_stands): a result not known yet is read by the class, which the walk answers
    fn kind_found(
        &mut self,
        binders: &[(Option<Class>, Value)],
        result: Value,
        least: bool,
    ) -> Rule<Kind> {
        let result = self.weak_head(result)?;
        // A result not known yet is read by the class, which answers it.
        if result.as_it_stands().sort_parts().is_some() {
            return Ok(Kind::Erased);
        }
        let class = self.counted_class(result, least)?;
        if class.in_program != Answer::No || class.used_once != Answer::No {
            return Ok(Kind::Runs);
        }
        for &(mark, type_) in binders {
            if mark == Some(Class::Tracked)
                || self
                    .counted_class(type_, least)?
                    .marked(mark)
                    .known_used_once()
            {
                return Ok(Kind::Runs);
            }
        }
        Ok(Kind::Erased)
    }
}

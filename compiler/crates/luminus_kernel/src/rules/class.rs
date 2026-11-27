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
//!   and `ghost` otherwise.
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

use luminus_terms::{Class, Declaration, Kind, Known};

use crate::rules::check::Check;
use crate::rules::count::{Bracket, Opened};
use crate::rules::run::{Part, Refusal, Run, Wrong};
use crate::rules::value::{Arguments, Global, Head, Holding, Local, Origin, RigidNode, Value};
use crate::rules::walk::{Asked, Kept, Part as WalkPart, Property, Shape};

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
    /// Whether the type is a token of one value: an `external` former of
    /// `tracked Type` none of whose binders has that sort
    /// (`language/theory.md`, Conversion and equality).
    pub token: bool,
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
            token: false,
        }
    }

    /// Whether both answers are known, whatever the type variables stand
    /// for.
    fn known(self) -> bool {
        self.in_program != Answer::Maybe && self.used_once != Answer::Maybe
    }

    /// Whether two values of the type convert whatever they are: it is a
    /// proposition or a token.
    #[must_use]
    pub fn single(self) -> bool {
        self.proposition || self.token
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
            token: false,
        }
    }

    /// What two branches share.
    fn shared(self, other: Self) -> Self {
        let share = |left, right| if left == right { left } else { Answer::Maybe };
        Self {
            in_program: share(self.in_program, other.in_program),
            used_once: share(self.used_once, other.used_once),
            proposition: self.proposition && other.proposition,
            token: self.token && other.token,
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
                Some(crate::rules::count::FaultKind::MarkDoesNotFit)
            )
    }

    /// Why a mark does not stand on a type of this class; none where it
    /// does.
    #[must_use]
    pub fn refuses(self, mark: Class) -> Option<crate::rules::count::FaultKind> {
        use crate::rules::count::FaultKind;
        let known_free = self.in_program == Answer::Yes && self.used_once == Answer::No;
        match mark {
            Class::Free if !known_free => Some(FaultKind::MarkDoesNotFit),
            Class::Linear if self.in_program == Answer::No => Some(FaultKind::MarkDoesNotFit),
            Class::Proposition if !self.proposition => Some(FaultKind::MarkDoesNotFit),
            Class::Tracked if known_free => Some(FaultKind::TrackedOnFree),
            _ => None,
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
    pub fn holds(self, field: Self) -> Self {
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

type Rule<'s, T, R> = Result<T, Refusal<<R as Run<'s>>::Unknown>>;

/// Whether two marks hold a value of a type of this class alike at every
/// instance, at each class an answer not known may come to, and the type
/// can have both.
fn held_alike(left: Option<Class>, right: Option<Class>, class: TypeClass) -> bool {
    let fits = |mark: Option<Class>| {
        mark.and_then(|mark| class.refuses(mark))
            != Some(crate::rules::count::FaultKind::MarkDoesNotFit)
    };
    if !fits(left) || !fits(right) {
        return false;
    }
    let either = |answer| match answer {
        Answer::Maybe => [Answer::No, Answer::Yes],
        known => [known, known],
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
pub type BinderAt<U> = (usize, Value<U>);

/// A question whose answer is told with whether it is final
/// (`Check::answered_begins`). Only `Check::answered_ends` takes it.
#[derive(Debug)]
#[must_use]
pub struct Answering(bool, Opened);

impl<'s, R: Run<'s>> Check<'s, R> {
    /// Opens a question whose answer is told with whether it is final
    /// (`answered_ends`). What is read around it is told nothing of it.
    /// O(1).
    pub fn answered_begins(&mut self) -> Answering {
        let before = std::mem::replace(&mut self.walking.unwhole, false);
        Answering(before, self.bracket_opens(Bracket::Answered))
    }

    /// Closes the question `answered_begins` opened: what it answered,
    /// and whether that is final, whether no class it read was found from
    /// a `type` that lacks constructors or from a kind that is the least
    /// so far. O(1).
    pub fn answered_ends<T>(&mut self, answering: Answering, value: T) -> Answered<T> {
        let Answering(before, opened) = answering;
        if !self.bracket_closes(Bracket::Answered, opened) {
            return Answered::NotFinal(value);
        }
        if std::mem::replace(&mut self.walking.unwhole, before) {
            Answered::NotFinal(value)
        } else {
            Answered::Final(value)
        }
    }

    /// What `walk`, a question of the kernel's own, answers, as
    /// `answered_begins` and `answered_ends` tell it.
    pub(crate) fn answered<T>(&mut self, walk: impl FnOnce(&mut Self) -> T) -> Answered<T> {
        let answering = self.answered_begins();
        let value = walk(self);
        self.answered_ends(answering, value)
    }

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
    pub(crate) fn marks_one(
        &mut self,
        left: Option<Class>,
        right: Option<Class>,
        type_: Value<R::Unknown>,
    ) -> Result<bool, Refusal<R::Unknown>> {
        if left == right {
            return Ok(true);
        }
        Ok(held_alike(left, right, self.class_of(type_)?))
    }

    /// Whether two binders, of two types that may differ, are apart by
    /// their marks: both classes known, and the two marks hold the values
    /// otherwise. None where a class is not known or waits.
    ///
    /// # Errors
    ///
    /// What the classes refuse but an unknown they wait on.
    pub(crate) fn marks_apart(
        &mut self,
        left: (Option<Class>, Value<R::Unknown>),
        right: (Option<Class>, Value<R::Unknown>),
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
    pub fn class_of(&mut self, type_: Value<R::Unknown>) -> Rule<'s, TypeClass, R> {
        self.walk(&mut ClassOf, type_)
    }

    /// The class of an `Array(T, n)`, which is that of `T`, and `free` at
    /// a length that is zero (`language/memory.md`, Arrays): its
    /// declaration states `linear Type`, the most a declared former can
    /// say. None for any other type.
    fn array_class(
        &mut self,
        node: crate::rules::value::RigidNode,
    ) -> Rule<'s, Option<TypeClass>, R> {
        if !matches!(
            self.known_name(node.global()),
            Some(Known::Former {
                table: Some(luminus_terms::Table::Array),
                ..
            })
        ) {
            return Ok(None);
        }
        let Some(arguments) = node.arguments.filter(|arguments| arguments.count() == 2) else {
            return Ok(None);
        };
        let held = self
            .state
            .region
            .value(arguments.start)
            .ok_or(Wrong::Malformed)?;
        let length = self
            .state
            .region
            .value(arguments.start + 1)
            .ok_or(Wrong::Malformed)?;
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
    fn known_proposition(&mut self, type_: Value<R::Unknown>) -> Rule<'s, bool, R> {
        match self.weak_head(type_)? {
            Value::Rigid(rigid) => {
                let node = self.state.region.rigids[rigid.0];
                Ok(self.stated_class(node)? == Some(Class::Proposition))
            }
            other => Ok(self.class_of(other)?.proposition),
        }
    }

    /// Whether a member is an `external` none of whose binders has the
    /// sort `tracked Type`. O(the binders).
    fn is_token_former(&mut self, global: Global) -> Rule<'s, bool, R> {
        if !matches!(
            self.state.declaration(&self.work, global, Part::Kind),
            Some(Declaration::External { .. })
        ) {
            return Ok(false);
        }
        let declared = self.state.type_by_rule(&self.work, global)?;
        if !matches!(self.weak_head(declared)?, Value::FunctionType(_)) {
            return Ok(true);
        }
        let mut telescope = self.telescope(declared)?;
        while telescope.given() < telescope.count() {
            let binder = self.parameter(&telescope)?;
            if matches!(
                self.weak_head(binder)?,
                Value::Sort(Some(Class::Tracked), _)
            ) {
                return Ok(false);
            }
            self.bind(&mut telescope)?;
        }
        Ok(true)
    }

    /// What is known of a type that waits: what the sort that is its type
    /// selects.
    fn selected_class(&mut self, type_: Value<R::Unknown>) -> Rule<'s, TypeClass, R> {
        let Some(sort) = self.type_of_waiting(type_)? else {
            return Err(self.refuse(type_, Wrong::NotAType));
        };
        match self.weak_head(sort)? {
            Value::Sort(class, _) => Ok(TypeClass::selected(class)),
            other => Err(self.refuse(other, Wrong::NotAType)),
        }
    }

    /// The class the sort that ends the declared type of a member writes,
    /// where the member is applied to all it takes.
    pub(crate) fn stated_class(&mut self, node: RigidNode) -> Rule<'s, Option<Class>, R> {
        let declared = self.state.declared_type(&self.work, node.mention)?;
        let result = match node.arguments {
            None => declared,
            Some(arguments) => {
                let mut telescope = self.telescope(declared)?;
                for position in 0..arguments.count {
                    let argument = self.state.region.value(arguments.start + position);
                    self.give(&mut telescope, argument.ok_or(Wrong::Malformed)?)?;
                }
                self.result(&telescope)?
            }
        };
        match self.weak_head(result)? {
            Value::Sort(class, _) => Ok(class),
            other => Err(self.refuse(other, Wrong::NotAType)),
        }
    }

    /// The class the fields of a `type` give it, at its arguments,
    /// whatever class it states.
    fn class_by_fields(&mut self, node: RigidNode) -> Rule<'s, TypeClass, R> {
        self.walk_former(&mut ClassOf, node)
    }

    /// Whether the first `count` arguments of two runs convert.
    pub(crate) fn same_arguments(
        &mut self,
        left: Option<Arguments>,
        right: Option<Arguments>,
        count: u32,
    ) -> Result<bool, Wrong> {
        let (left, right) = (
            left.unwrap_or(Arguments::NONE),
            right.unwrap_or(Arguments::NONE),
        );
        if left.count.min(count) != right.count.min(count) {
            return Ok(false);
        }
        for position in 0..left.count.min(count) {
            let one = self.state.region.value(left.start + position);
            let other = self.state.region.value(right.start + position);
            let (one, other) = (one.ok_or(Wrong::Malformed)?, other.ok_or(Wrong::Malformed)?);
            if !self.conversion(one, other)?.is_equal() {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether a field of a `type` is used once, at variables for its
    /// parameters: those `parameters` gave.
    pub(crate) fn fields_used_once(
        &mut self,
        former: Global,
        parameters: Option<&crate::rules::typing::Telescope>,
    ) -> Rule<'s, bool, R> {
        let mention = self.state.by_rule(former)?;
        let arguments = parameters.map(|telescope| self.given(telescope));
        let class = self.class_by_fields(RigidNode { mention, arguments })?;
        Ok(class.used_once != Answer::No)
    }

    /// The class a value held `tracked` is read at: a `ghost type` is read
    /// by its fields there, which may hold a token.
    fn class_under_tracked(&mut self, type_: Value<R::Unknown>) -> Rule<'s, TypeClass, R> {
        let weak = self.weak_head(type_)?;
        if let Value::Rigid(rigid) = weak {
            let node = self.state.region.rigids[rigid.0];
            if self.stated_class(node)? == Some(Class::Ghost)
                && let Some(Declaration::Former { .. }) =
                    self.state
                        .declaration(&self.work, node.global(), Part::Kind)
            {
                return self.nested(|check| check.class_by_fields(node));
            }
        }
        self.class_of(weak)
    }

    /// How a binder of a type holds its value, under its mark, inside a
    /// value held at `inside`: `Linear` for a binder that stands alone.
    ///
    /// # Errors
    ///
    /// What `class_of` refuses.
    pub fn held(
        &mut self,
        mark: Option<Class>,
        type_: Value<R::Unknown>,
        inside: Held,
    ) -> Rule<'s, Held, R> {
        if mark == Some(Class::Ghost) || inside == Held::Ghost {
            return Ok(Held::Ghost);
        }
        let class = if mark == Some(Class::Tracked) || inside == Held::Tracked {
            self.class_under_tracked(type_)?
        } else {
            self.class_of(type_)?
        };
        Ok(inside.holds(Held::of(mark, class)))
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
    pub fn held_local(&mut self, local: Local<R::Unknown>) -> Rule<'s, Held, R> {
        let mut chain = vec![local];
        while let Origin::Field {
            from: Value::Local(from),
            ..
        } = self.state.region.locals[chain[chain.len() - 1].0].origin
        {
            if chain.contains(&from) {
                break;
            }
            chain.push(from);
        }
        let mut held = Held::Linear;
        for &local in chain.iter().rev() {
            let node = self.state.region.locals[local.0];
            held = match node.origin {
                Origin::Bound(Holding::Erased)
                | Origin::Field {
                    holding: Holding::Erased,
                    ..
                } => Held::Ghost,
                Origin::Bound(Holding::Held { mark, tracked })
                | Origin::Field {
                    holding: Holding::Held { mark, tracked },
                    ..
                } => {
                    let inside = if tracked && held != Held::Ghost {
                        Held::Tracked
                    } else {
                        held
                    };
                    self.held(mark, node.type_, inside)?
                }
                Origin::Made | Origin::Constant | Origin::Allocated | Origin::Join { .. } => {
                    self.held(None, node.type_, held)?
                }
            };
        }
        Ok(held)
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
    pub fn declared_erased(&mut self, type_: Value<R::Unknown>) -> Rule<'s, bool, R> {
        let mut type_ = self.weak_head(type_)?;
        if let Value::Rigid(rigid) = type_ {
            let former = self.state.region.rigids[rigid.0];
            let declared = self.state.declared_type(&self.work, former.mention)?;
            if let Value::FunctionType(closure) = self.weak_head(declared)? {
                let mut telescope = self.telescope_of(closure)?;
                while telescope.given() < telescope.count() {
                    self.bind(&mut telescope)?;
                }
                let arguments = Some(self.given(&telescope));
                type_ = self.state.region.rigid(RigidNode {
                    arguments,
                    ..former
                });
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
    /// function types asks only this.
    ///
    /// # Errors
    ///
    /// As `class_of`.
    pub(crate) fn counted_class(&mut self, type_: Value<R::Unknown>) -> Rule<'s, TypeClass, R> {
        let type_ = self.weak_head(type_)?;
        let Value::FunctionType(closure) = type_ else {
            return self.class_of(type_);
        };
        let node = self.state.region.closures[closure.0];
        Ok(kind_class(self.kind_of_class(node)?))
    }

    /// The kind of a function type that states none: erased where its
    /// result is a type, or is `ghost` with no binder declared of a type
    /// known to be used once, and one that runs otherwise. A function
    /// with no `->` states that it runs.
    pub(crate) fn kind_found(
        &mut self,
        binders: &[(Option<Class>, Value<R::Unknown>)],
        result: Value<R::Unknown>,
    ) -> Rule<'s, Kind, R> {
        let result = self.weak_head(result)?;
        if let Value::Sort(..) = result {
            return Ok(Kind::Erased);
        }
        let class = self.counted_class(result)?;
        if class.in_program != Answer::No || class.used_once != Answer::No {
            return Ok(Kind::Runs);
        }
        for &(mark, type_) in binders {
            if mark == Some(Class::Tracked)
                || self.counted_class(type_)?.marked(mark).known_used_once()
            {
                return Ok(Kind::Runs);
            }
        }
        Ok(Kind::Erased)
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
    pub fn defaults_no_call_finds(
        &mut self,
        function_type: Value<R::Unknown>,
    ) -> Rule<'s, Vec<BinderAt<R::Unknown>>, R> {
        let mut telescope = self.telescope(function_type)?;
        let signs = self.signature(&telescope)?;
        let closure = self.closure_of(&telescope);
        let given = telescope.given() as usize;
        let mut binders = Vec::new();
        while telescope.given() < telescope.count() {
            let type_ = self.parameter(&telescope)?;
            let variable = self.state.region.local(type_);
            self.give(&mut telescope, variable)?;
            binders.push((variable, type_));
        }
        let result = self.result(&telescope)?;
        if matches!(self.weak_head(result)?, Value::Sort(..)) {
            return Ok(Vec::new());
        }
        let mut none = Vec::new();
        for (position, &(variable, type_)) in binders.iter().enumerate() {
            let sign = &signs[given + position];
            if sign.asked != crate::rules::shape::Asked::Found {
                continue;
            }
            // A binder that runs takes no default, and a token is found
            // by the search: only a binder held erased is asked.
            // A type whose head is a variable is what the value of that
            // variable makes it, at each call: an `Owes` of a trait is
            // `Unit` at one instance and a fact at another.
            let open = match self.weak_head(type_)? {
                Value::Local(_) => true,
                Value::Neutral(neutral) => {
                    matches!(self.state.region.neutrals[neutral.0].head, Head::Local(_))
                }
                _ => false,
            };
            // A key is given at each call that is compiled.
            let key = self
                .state
                .binder(&self.work, closure, given + position)?
                .constant;
            let answered = open
                || key
                || !matches!(self.one_value(type_), Ok(None))
                || !matches!(self.found_in_scope(type_), Ok(false))
                || !matches!(self.held(sign.mark, type_, Held::Linear), Ok(Held::Ghost));
            let Value::Local(local) = variable else {
                continue;
            };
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
    pub fn takes_or_gives_used_once(
        &mut self,
        function_type: Value<R::Unknown>,
    ) -> Rule<'s, bool, R> {
        let mut telescope = self.telescope(function_type)?;
        if self.telescope_kind(&telescope)? == Kind::Erased {
            return Ok(false);
        }
        while telescope.given() < telescope.count() {
            let mark = self.next_binder(&telescope)?.mark;
            let type_ = self.parameter(&telescope)?;
            if mark == Some(Class::Tracked) || self.class_of(type_)?.marked(mark).known_used_once()
            {
                return Ok(true);
            }
            let variable = self.state.region.local(type_);
            self.give(&mut telescope, variable)?;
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
pub(crate) struct ClassOf;

impl<'s, R: Run<'s>> Property<'s, R> for ClassOf {
    type Answer = TypeClass;

    fn asked(&self) -> Asked {
        Asked::Class
    }

    fn assumed(&self) -> TypeClass {
        TypeClass::GHOST
    }

    // A tuple type of propositions is one.
    fn start(&self, shape: Shape<R::Unknown>) -> TypeClass {
        match shape {
            Shape::Tuple(_) => TypeClass {
                proposition: true,
                ..TypeClass::GHOST
            },
            _ => TypeClass::GHOST,
        }
    }

    fn leaf(
        &mut self,
        check: &mut Check<'s, R>,
        type_: Value<R::Unknown>,
        shape: Shape<R::Unknown>,
    ) -> Rule<'s, Option<TypeClass>, R> {
        match shape {
            Shape::Unknown(unknown) => Err(Refusal::Stuck(unknown)),
            Shape::Sort => Ok(Some(TypeClass::GHOST)),
            Shape::Function(closure) => {
                let node = check.state.region.closures[closure.0];
                let class = kind_class(check.kind_of_class(node)?);
                // A function type to a proposition is a proposition.
                let mut telescope = check.telescope_of(closure)?;
                while telescope.given() < telescope.count() {
                    check.bind(&mut telescope)?;
                }
                let result = check.result(&telescope)?;
                let proposition = match check.known_proposition(result) {
                    Ok(proposition) => proposition,
                    Err(Refusal::Stuck(_)) => false,
                    Err(wrong) => return Err(wrong),
                };
                Ok(Some(TypeClass {
                    proposition,
                    ..class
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
                    return Ok(Some(TypeClass {
                        token: class == Class::Tracked && check.is_token_former(node.global())?,
                        ..TypeClass::stated(class)
                    }));
                }
                match shape {
                    Shape::Former(_) => Ok(None),
                    // A declared type that writes bare `Type` is refused
                    // where it is declared; until then nothing is known of
                    // it. A `type` declared ahead has its class with its
                    // constructors.
                    _ => {
                        let own = check.state.own(node.global());
                        check.walking.unwhole |= own;
                        Ok(Some(if own && check.class_least {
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
    fn enters(&self, part: &WalkPart<R::Unknown>) -> bool {
        part.polarity == luminus_terms::Polarity::Contained && part.variable.is_some()
    }

    // A field held `tracked` reads a `ghost type` by its fields, as a
    // binder held so does (`held`).
    fn part(
        &mut self,
        check: &mut Check<'s, R>,
        part: &WalkPart<R::Unknown>,
    ) -> Rule<'s, TypeClass, R> {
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
        check: &mut Check<'s, R>,
        node: RigidNode,
        mut class: TypeClass,
    ) -> Rule<'s, TypeClass, R> {
        if check.needs_tag(node.global())? {
            class.in_program = class.in_program.max(class.used_once);
        }
        Ok(class)
    }

    fn kept(&self, class: TypeClass) -> Option<Kept> {
        Some(Kept::Class(class))
    }

    fn unkept(&self, kept: Kept) -> Option<TypeClass> {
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

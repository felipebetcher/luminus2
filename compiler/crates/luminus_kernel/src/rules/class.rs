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
use crate::rules::evaluate::Arm;
use crate::rules::run::{Conversion, Part, Refusal, Run, Wrong};
use crate::rules::value::{
    Arguments, ClosureNode, Elimination, Global, Head, Holding, Local, Origin, RigidNode, Value,
};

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

/// A type whose class is being found.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Inside {
    Former(Global, Option<Arguments>),
    Match(ClosureNode),
}

type Rule<'s, T, R> = Result<T, Refusal<<R as Run<'s>>::Unknown>>;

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

impl<'s, R: Run<'s>> Check<'s, R> {
    /// What `walk` answers, and whether it is final: whether no class it
    /// read was found from a `type` that lacks constructors or from a
    /// kind that is the least so far. What is read around it is told
    /// nothing of it.
    pub fn answered<T>(&mut self, walk: impl FnOnce(&mut Self) -> T) -> Answered<T> {
        let before = std::mem::replace(&mut self.class_unwhole, false);
        let value = walk(self);
        if std::mem::replace(&mut self.class_unwhole, before) {
            Answered::NotFinal(value)
        } else {
            Answered::Final(value)
        }
    }

    /// The class of a type.
    ///
    /// # Errors
    ///
    /// The unknown the type waits on, `NotAType` for what is no type, and
    /// the bound of the check.
    pub fn class_of(&mut self, type_: Value<R::Unknown>) -> Rule<'s, TypeClass, R> {
        let type_ = self.weak_head(type_)?;
        // A class found before a variable was defined may be less than
        // the type has under the definition.
        let floor = self.state.region.class_floor().0;
        if self.state.shortcuts.kept
            && let Some(known) = self.state.region.classes.get_since(type_, floor)
        {
            return Ok(known);
        }
        let depth = self.classes_inside.len();
        let found = self.answered(|check| check.nested(|check| check.class_of_head(type_)));
        // A class that is not final makes what read it not final.
        let final_ = found.is_final();
        self.class_unwhole |= !final_;
        let class = found.value()?;
        if final_ && self.class_met_again >= depth {
            self.state.region.classes.insert_since(type_, class, floor);
        }
        Ok(class)
    }

    fn class_of_head(&mut self, type_: Value<R::Unknown>) -> Rule<'s, TypeClass, R> {
        match type_ {
            Value::Sort(..) => Ok(TypeClass::GHOST),
            Value::FunctionType(closure) => {
                let node = self.state.region.closures[closure.0];
                let class = kind_class(self.kind_of_class(node)?);
                // A function type to a proposition is a proposition.
                let mut telescope = self.telescope_of(closure)?;
                while telescope.given() < telescope.count() {
                    self.bind(&mut telescope)?;
                }
                let result = self.result(&telescope)?;
                let proposition = match self.known_proposition(result) {
                    Ok(proposition) => proposition,
                    Err(Refusal::Stuck(_)) => false,
                    Err(wrong) => return Err(wrong),
                };
                Ok(TypeClass {
                    proposition,
                    ..class
                })
            }
            // A row type is a function type to an equality.
            Value::Over(_) => Ok(TypeClass {
                proposition: true,
                ..TypeClass::GHOST
            }),
            Value::TupleType(closure) => {
                let telescope = self.telescope_of(closure)?;
                let start = TypeClass {
                    proposition: true,
                    ..TypeClass::GHOST
                };
                self.fields_class(telescope, start)
            }
            Value::Rigid(rigid) => {
                let node = self.state.region.rigids[rigid.0];
                if let Some(class) = self.array_class(node)? {
                    return Ok(class);
                }
                match self.stated_class(node)? {
                    Some(class) => Ok(TypeClass {
                        token: class == Class::Tracked && self.is_token_former(node.global())?,
                        ..TypeClass::stated(class)
                    }),
                    None => self.class_by_fields(node),
                }
            }
            Value::Neutral(neutral)
                if matches!(
                    self.state.region.neutrals[neutral.0].elimination,
                    Some(Elimination::Match(_))
                ) =>
            {
                self.match_class(type_)
            }
            Value::Local(_) | Value::Neutral(_) => self.selected_class(type_),
            other => Err(self.refuse(other, Wrong::NotAType)),
        }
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
            self.state.declaration(&self.run, global, Part::Kind),
            Some(Declaration::External { .. })
        ) {
            return Ok(false);
        }
        let declared = self.state.type_by_rule(&self.run, global)?;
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
        let declared = self.state.declared_type(&self.run, node.mention)?;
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

    /// The class the fields of a `type` give it, at its arguments.
    fn class_by_fields(&mut self, node: RigidNode) -> Rule<'s, TypeClass, R> {
        let own = self.state.own(node.global());
        let Some(Declaration::Former { parameters, .. }) =
            self.state.declaration(&self.run, node.global(), Part::Kind)
        else {
            // A declared type that writes bare `Type` is refused where it
            // is declared; until then nothing is known of it. A `type`
            // declared ahead has its class with its constructors.
            self.class_unwhole |= own;
            return Ok(if own && self.class_least {
                TypeClass::GHOST
            } else {
                TypeClass::selected(None)
            });
        };
        // The constructors so far give a class that the later ones may
        // raise.
        self.class_unwhole |= own && !self.run.former_whole(node.global().member);
        for at in 0..self.classes_inside.len() {
            let Inside::Former(global, arguments) = self.classes_inside[at] else {
                continue;
            };
            // The fields of a `type` see its parameters and no index.
            if self.state.same_global(global, node.global())
                && self.same_instance(arguments, node.arguments, parameters)?
            {
                self.class_met_again = self.class_met_again.min(at);
                return Ok(TypeClass::GHOST);
            }
        }
        let depth = self.classes_inside.len();
        self.classes_inside
            .push(Inside::Former(node.global(), node.arguments));
        let class = self.constructors_class(node);
        self.classes_inside.truncate(depth);
        if self.class_met_again >= depth {
            self.class_met_again = usize::MAX;
        }
        class
    }

    fn constructors_class(&mut self, node: RigidNode) -> Rule<'s, TypeClass, R> {
        let constructors = self.state.constructor_mentions(&self.run, node.mention);
        let mut class = TypeClass::GHOST;
        for &constructor in &constructors {
            if let (Some(telescope), _) = self.fields_of(node, constructor)? {
                class = self.fields_class(telescope, class)?;
            }
        }
        if self.needs_tag(node.global())? {
            class.in_program = class.in_program.max(class.used_once);
        }
        Ok(class)
    }

    /// Joins to a class the fields a telescope has left, each under a new
    /// variable for those before it.
    fn fields_class(
        &mut self,
        mut telescope: crate::rules::typing::Telescope,
        mut class: TypeClass,
    ) -> Rule<'s, TypeClass, R> {
        while telescope.given() < telescope.count() {
            let mark = self.next_binder(&telescope)?.mark;
            let field = self.parameter(&telescope)?;
            // A field held `tracked` reads a `ghost type` by its fields,
            // as a binder held so does (`held`).
            let read = if mark == Some(Class::Tracked) {
                self.class_under_tracked(field)?
            } else {
                self.class_of(field)?
            };
            class = class.join(read.marked(mark));
            let variable = self.state.region.local(field);
            self.give(&mut telescope, variable)?;
        }
        Ok(class)
    }

    /// Whether two runs of arguments of one `type` give its fields one
    /// class: at each of the first `count`, the two convert, or are two
    /// types of one class whose answers are all known and final (the
    /// head of this module).
    fn same_instance(
        &mut self,
        left: Option<Arguments>,
        right: Option<Arguments>,
        count: u32,
    ) -> Rule<'s, bool, R> {
        let (left, right) = (
            left.unwrap_or(Arguments::NONE),
            right.unwrap_or(Arguments::NONE),
        );
        if left.count.min(count) != right.count.min(count) {
            return Ok(false);
        }
        // A mention whose arguments are each a part of those above it
        // came from those arguments, not from the fields of the `type`:
        // it is expanded, and it ends, since each is smaller.
        let mut within = true;
        for position in 0..left.count.min(count) {
            let above = self.state.region.value(left.start + position);
            let below = self.state.region.value(right.start + position);
            let (above, below) = (
                above.ok_or(Wrong::Malformed)?,
                below.ok_or(Wrong::Malformed)?,
            );
            if !self.occurs_within(below, above)? {
                within = false;
                break;
            }
        }
        if within {
            let mut equal = true;
            for position in 0..left.count.min(count) {
                let above = self.state.region.value(left.start + position);
                let below = self.state.region.value(right.start + position);
                let (above, below) = (
                    above.ok_or(Wrong::Malformed)?,
                    below.ok_or(Wrong::Malformed)?,
                );
                if self.convert(above, below)? != Conversion::Equal {
                    equal = false;
                    break;
                }
            }
            return Ok(equal);
        }
        for position in 0..left.count.min(count) {
            let one = self.state.region.value(left.start + position);
            let other = self.state.region.value(right.start + position);
            let (one, other) = (one.ok_or(Wrong::Malformed)?, other.ok_or(Wrong::Malformed)?);
            if self.convert(one, other)? == Conversion::Equal {
                continue;
            }
            if self.class_of_argument {
                return Ok(false);
            }
            let (Some(one), Some(other)) = (self.final_class(one)?, self.final_class(other)?)
            else {
                return Ok(false);
            };
            if one != other {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether `part` converts with `whole` or with a type inside it: an
    /// argument of a former, or the type of a field of a tuple type, at
    /// any depth. O(the nodes of `whole`, each a conversion), on a stack
    /// of its own.
    fn occurs_within(
        &mut self,
        part: Value<R::Unknown>,
        whole: Value<R::Unknown>,
    ) -> Rule<'s, bool, R> {
        let mut work = vec![whole];
        while let Some(at) = work.pop() {
            self.state.step()?;
            if self.convert(part, at)? == Conversion::Equal {
                return Ok(true);
            }
            match self.weak_head(at)? {
                Value::Rigid(rigid) => {
                    let given = self.state.region.rigids[rigid.0]
                        .arguments
                        .unwrap_or(Arguments::NONE);
                    for position in 0..given.count {
                        let argument = self.state.region.value(given.start + position);
                        work.push(argument.ok_or(Wrong::Malformed)?);
                    }
                }
                Value::TupleType(closure) => {
                    let mut telescope = self.telescope_of(closure)?;
                    while telescope.given() < telescope.count() {
                        work.push(self.parameter(&telescope)?);
                        self.bind(&mut telescope)?;
                    }
                }
                _ => {}
            }
        }
        Ok(false)
    }

    /// The class of an argument where it is a type whose class has every
    /// answer known and rests on no type that is still being found; none
    /// otherwise.
    fn final_class(&mut self, argument: Value<R::Unknown>) -> Rule<'s, Option<TypeClass>, R> {
        let met = std::mem::replace(&mut self.class_met_again, usize::MAX);
        self.class_of_argument = true;
        let found = self.class_of(argument);
        self.class_of_argument = false;
        let rests = self.class_met_again != usize::MAX;
        self.class_met_again = met;
        match found {
            Ok(class)
                if !rests
                    && class.in_program != Answer::Maybe
                    && class.used_once != Answer::Maybe =>
            {
                Ok(Some(class))
            }
            Ok(_) | Err(Refusal::Stuck(_) | Refusal::Wrong(Wrong::NotAType)) => Ok(None),
            Err(wrong) => Err(wrong),
        }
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
            if self.convert(one, other)? != Conversion::Equal {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The class of a `match` that waits: each answer its branches share,
    /// a branch that is the same `match` again not counting.
    fn match_class(&mut self, type_: Value<R::Unknown>) -> Rule<'s, TypeClass, R> {
        let Value::Neutral(neutral) = type_ else {
            return Err(Wrong::Malformed.into());
        };
        let node = self.state.region.neutrals[neutral.0];
        let Some(Elimination::Match(closure)) = node.elimination else {
            return Err(Wrong::Malformed.into());
        };
        let closure = self.state.region.closures[closure.0];
        let Some(scrutinee) = node.eliminated() else {
            return self.selected_class(type_);
        };
        let Some(scrutinee_type) = self.type_of_waiting(scrutinee)? else {
            return self.selected_class(type_);
        };
        let Value::Rigid(former) = self.weak_head(scrutinee_type)? else {
            return self.selected_class(type_);
        };
        let former = self.state.region.rigids[former.0];
        let again = |check: &Self, other: ClosureNode| {
            check.classes_inside.iter().any(
                |inside| matches!(inside, Inside::Match(met) if check.state.same_term(*met, other)),
            )
        };
        if again(self, closure) {
            return self.selected_class(type_);
        }
        let depth = self.classes_inside.len();
        self.classes_inside.push(Inside::Match(closure));
        let class = self.branches_class(scrutinee, former, closure);
        self.classes_inside.truncate(depth);
        match class {
            Ok(class) => Ok(class.unwrap_or(TypeClass::GHOST)),
            // A branch read outside the refinement it is checked under,
            // where the scrutinee is no variable, may hold a value whose
            // type only that refinement gives: the sort of the `match`
            // bounds the class of every branch.
            Err(Refusal::Wrong(Wrong::NotAType)) => self.selected_class(type_),
            Err(refusal) => Err(refusal),
        }
    }

    /// The class all branches share. Each is read as the rule checks it:
    /// a scrutinee that is a variable is defined as the constructor of
    /// the branch for its extent, so what has a type only there is read.
    fn branches_class(
        &mut self,
        scrutinee: Value<R::Unknown>,
        former: RigidNode,
        closure: ClosureNode,
    ) -> Rule<'s, Option<TypeClass>, R> {
        let variable = match self.force(scrutinee)? {
            Value::Local(local) if self.local_value(local).is_none() => Some(local),
            _ => None,
        };
        let constructors = self.state.constructor_mentions(&self.run, former.mention);
        let (written, default) = self.state.match_branches(&self.run, closure)?;
        let mut shared: Option<TypeClass> = None;
        // Each arm, the fields it binds, and the constructor it stands for.
        type Branch<U> = (Arm, Vec<Value<U>>, Option<Value<U>>);
        let mut arms: Vec<Branch<R::Unknown>> = Vec::new();
        for (number, _) in written {
            let constructor = *constructors.get(number as usize).ok_or(Wrong::Malformed)?;
            let constructed = self.constructed(former, constructor, closure.environment)?;
            let bound = constructed
                .fields
                .into_iter()
                .map(|field| field.0)
                .collect();
            arms.push((Arm::Constructor(number), bound, Some(constructed.value)));
        }
        if default {
            arms.push((Arm::Default, Vec::new(), None));
        }
        for (arm, bound, value) in arms {
            let before = self.state.region.refined();
            if let (Some(local), Some(value)) = (variable, value) {
                self.state.region.refine(local, value);
            }
            let class = self.branch_class(closure, arm, &bound);
            self.state.region.restore(before);
            if let Some(class) = class? {
                shared = Some(shared.map_or(class, |shared| shared.shared(class)));
            }
        }
        Ok(shared)
    }

    /// The class of one branch, none where it is the `match` itself again.
    fn branch_class(
        &mut self,
        closure: ClosureNode,
        arm: Arm,
        bound: &[Value<R::Unknown>],
    ) -> Rule<'s, Option<TypeClass>, R> {
        let branch = self.state.enter_branch(&self.run, closure, arm, bound)?;
        let branch = self.weak_head(branch)?;
        if let Value::Neutral(neutral) = branch
            && let Some(Elimination::Match(inner)) =
                self.state.region.neutrals[neutral.0].elimination
        {
            let inner = self.state.region.closures[inner.0];
            if self.state.same_term(inner, closure) {
                return Ok(None);
            }
        }
        Ok(Some(self.class_of(branch)?))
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
                    self.state.declaration(&self.run, node.global(), Part::Kind)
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
            let declared = self.state.declared_type(&self.run, former.mention)?;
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
    /// A key is given at each call that is compiled, a type whose head is
    /// a variable is what each call makes it, and `proposed` says which
    /// types a stage of whoever proposes the block answers for: the table
    /// of instances. A binder whose type waits on an unknown is none of
    /// them. O(the binders squared
    /// in the worst case, each a read of a type).
    ///
    /// # Errors
    ///
    /// `NotAFunction`, and the bound of the check.
    pub fn defaults_no_call_finds(
        &mut self,
        function_type: Value<R::Unknown>,
        proposed: &mut dyn FnMut(&mut Self, Value<R::Unknown>) -> bool,
    ) -> Rule<'s, Vec<usize>, R> {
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
                .binder(&self.run, closure, given + position)?
                .constant;
            let answered = open
                || key
                || proposed(self, type_)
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
                none.push(position);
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

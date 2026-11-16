//! The walk of a type (`language/theory.md`, What a type is made of): one
//! decomposition of a type into its parts, and one driver that reads a
//! property of a type through them.
//!
//! **The decomposition.** A type at its weak head is one `Shape`: a sort,
//! a function type, a row type, a tuple type, a `type` at its arguments, a
//! declared former, a member of the block declared ahead of its statement,
//! a `match` that waits, or a value that waits on a variable. Its parts
//! (`each_part`) each stand at a polarity, the vocabulary of the
//! positions of a type:
//!
//! - a field of a tuple type, or of a constructor of a `type` at its
//!   parameters, is `Contained`, with the mark of its binder;
//! - a binder of a function type is `Negative`, and its result
//!   `Positive`;
//! - an argument of a declared former is what its declaration states of
//!   the binder (`Declaration::External`), and `Mixed` where it states
//!   nothing or the binder is no sort.
//!
//! Each part after the first is read under a new variable for those
//! before it. The branches of a `match` that waits are not parts: the
//! driver reads each under the refinement of its scrutinee, and joins
//! them by `across`, as an instance that picks one would. Where the
//! scrutinee is made of a field a walk in work bound (`each_field`), it is
//! a value whoever builds the type chooses: the branches are joined by
//! `either`, as constructors are, and a branch that is the same `match`
//! again is a further value, which the walk assumes.
//!
//! **The driver** (`walk`) reads a property through the parts, where the
//! property says which it enters, what it answers at a leaf, and how the
//! answers of the parts make the whole (`Property`): the fields of a
//! constructor by `join`, and the constructors of a `type` by `either`,
//! a sum of products. It owns what every property needs alike:
//!
//! - **the memo**: one memo of the region by the property and the type
//!   value (`Region::walked`), where the property is kept, forgotten at
//!   the end of a refinement as what was found under it is;
//! - **the stack** of the `type`s and the `match`es being read, of every
//!   property at once (`Check::walking`), so a walk that a property asks
//!   from inside another reading of it, as the class of a function type
//!   asks the class of its binders, meets the types read around it;
//! - **cycles**. A `type` met again inside its own reading at parameters
//!   that convert is answered by the property's assumption, the identity
//!   of how it joins parts: the least answer for the class and for "holds
//!   a code address", the greatest for a judgment. At other parameters it
//!   is the same assumption where each argument that differs is a type
//!   with the same final answer of the property as the one in its place:
//!   no rule takes a type apart (rule 3 of Rules), so a field reads a type
//!   argument only through the walk of the same property, and the answer
//!   of the `type` follows from those of its type arguments
//!   (`Nest(T)` holding a `Nest((T, T))` is read once). A mention whose
//!   arguments are each a part of those above it came from those
//!   arguments, not from the fields, and is compared by conversion alone.
//!   Any other mention is read again, within the bound of the stack. A
//!   `match` met again on the same terms inside one of its branches adds
//!   nothing;
//! - **provisional answers**. An answer that leaned on the assumption of a
//!   type further out is not kept, since that type may yet add to it, and
//!   neither is one that read a `type` of the block in work that lacks
//!   constructors (`Run::former_whole`). These are the provisional
//!   results of rustc's search graph
//!   (`rustc_next_trait_solver/src/solve/search_graph`), whose structural
//!   traits read the parts of a type from one table
//!   (`solve/assembly/structural_traits.rs`), as each property here does.
//!
//! Time: one visit of each part of each type value a property is asked
//! of, each kept in the memo where the property is kept; a `type` costs
//! its fields once for each of its applications that is another value,
//! and a mention at other arguments the answers of those arguments, each
//! kept. Space: the answers kept, and the stack of what is being read.

use luminus_terms::{Class, Declaration, Polarities, Polarity};

use crate::rules::check::Check;
use crate::rules::class::TypeClass;
use crate::rules::evaluate::Arm;
use crate::rules::mentions::{Met, Walk as MentionsWalk};
use crate::rules::run::{Conversion, Part as Read, Refusal, Run, Wrong};
use crate::rules::value::{
    Arguments, Closure, ClosureNode, Elimination, Global, Local, Neutral, RigidNode, Value,
};

type Rule<'s, T, R> = Result<T, Refusal<<R as Run<'s>>::Unknown>>;

/// A type at its weak head and its shape.
type Shaped<U> = (Value<U>, Shape<U>);

/// What reads each part of a type, and says whether the walk is done.
type EachPart<'e, 's, R> =
    dyn FnMut(&mut Check<'s, R>, Part<<R as Run<'s>>::Unknown>) -> Rule<'s, bool, R> + 'e;

/// A variable the walk made, and the one made before at its field that it
/// stands for.
type Renamed<U> = (Local<U>, Value<U>);

/// A type at its weak head, as a walk of its parts reads it.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Shape<U> {
    /// A sort.
    Sort,
    /// A function type.
    Function(Closure),
    /// A row type: a function type to an equality.
    Row,
    /// A tuple type.
    Tuple(Closure),
    /// A `type` at its arguments.
    Former(RigidNode),
    /// A declared former, or a declared type, with the polarity of each
    /// binder.
    Declared(RigidNode, Polarities),
    /// A member of the block in work declared ahead of its statement:
    /// its type alone is known.
    Ahead(RigidNode),
    /// A `match` that waits.
    Branches(Neutral<U>),
    /// A value that waits on a variable: a variable, an application of
    /// one, a projection or a call that does not reduce.
    Waiting,
    /// A value that waits on an unknown of whoever runs the rules.
    Unknown(U),
}

/// Where a field is: the former, the number of its constructor, and the
/// number of the field.
pub(crate) type FieldPlace = (Global, u32, u32);

/// A part of a type: its type, the polarity it stands at, and the mark of
/// its binder. An argument of a declared former for a binder that is no
/// sort is a value, and no type (`of_a_sort`). A binder of a function type
/// and a field are read under a new variable (`variable`), a field with its
/// place.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Part<U> {
    pub(crate) type_: Value<U>,
    pub(crate) polarity: Polarity,
    pub(crate) mark: Option<Class>,
    pub(crate) of_a_sort: bool,
    pub(crate) variable: Option<Value<U>>,
    pub(crate) place: Option<FieldPlace>,
}

/// Which property a walk reads, for the stack and the memo.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Asked {
    /// Whether a value of the type may hold a code address (`action.rs`).
    Code,
    /// Whether a value of the type holds a declared former the rules
    /// look for (`Sought`).
    Holds(Sought),
    /// Whether a value of the type holds a function type with what is
    /// chosen at compile time (`typing.rs`).
    Chosen,
    /// A judgment read off the type (`judgment.rs`).
    Judgment(crate::rules::judgment::Judgment),
    /// The class of the type (`class.rs`).
    Class,
    /// Whether every value of the type is one value (`convert.rs`).
    OneValue,
    /// Whether a value of the type can be built (`built.rs`).
    Built,
}

/// An answer the memo keeps.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Kept {
    Holds(bool),
    Class(TypeClass),
    Built(crate::rules::built::Built),
}

/// What is being read, by every walk at once: a `type` with its
/// arguments and how many variables the walks had made when it was met,
/// or a `match`.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Inside {
    Former(Global, Option<Arguments>, usize),
    Match(ClosureNode),
}

/// The variables a walk made for the binders and the fields it
/// entered, each field with its place.
pub(crate) type MadeInside<U> = Vec<(Value<U>, Option<FieldPlace>)>;

/// The state of the walks being read (`Check::walking`).
#[derive(Clone, Debug)]
pub(crate) struct Walking<U> {
    /// What is being read, outermost first, each with the property that
    /// reads it.
    inside: Vec<(Asked, Inside)>,
    /// The fields the walks in work bound, and the pieces a branch bound
    /// of one: the values whoever builds the type read chooses
    /// (`each_field`).
    chosen: Vec<Value<U>>,
    /// The variables made for the binders and the fields a walk that
    /// records them entered, each field with its place (`Property::records`).
    made: Vec<(Value<U>, Option<FieldPlace>)>,
    /// The outermost of them an answer leaned on since it was last
    /// raised: an answer found while leaning on one further out is not
    /// kept.
    leaned: usize,
    /// Whether an answer read a `type` of the block in work that lacks
    /// constructors since this was last lowered.
    unwhole: bool,
    /// Whether the answers of two arguments are being compared, to tell
    /// whether a type is met again: that comparison nests once.
    comparing: bool,
}

impl<U> Walking<U> {
    pub(crate) fn new() -> Self {
        Self {
            inside: Vec::new(),
            chosen: Vec::new(),
            made: Vec::new(),
            leaned: usize::MAX,
            unwhole: false,
            comparing: false,
        }
    }
}

/// A property of a type, read by the driver (`Check::walk`).
pub(crate) trait Property<'s, R: Run<'s>> {
    type Answer: Copy + PartialEq;

    /// Which property it is.
    fn asked(&self) -> Asked;

    /// The answer of a cycle and of a type of no part: the identity of
    /// `join`.
    fn assumed(&self) -> Self::Answer;

    /// The answer of a `type` met again inside its own reading: by
    /// default the assumption, the identity of `join`. A property whose
    /// least answer is not that identity says it here.
    fn cycle(&self) -> Self::Answer {
        self.assumed()
    }

    /// The answer the parts of a shape are joined to: by default the
    /// assumption.
    fn start(&self, shape: Shape<R::Unknown>) -> Self::Answer {
        let _ = shape;
        self.assumed()
    }

    /// The answer of a type the property reads without its parts, or
    /// none to read them.
    ///
    /// # Errors
    ///
    /// What the rules it reads refuse.
    fn leaf(
        &mut self,
        check: &mut Check<'s, R>,
        type_: Value<R::Unknown>,
        shape: Shape<R::Unknown>,
    ) -> Rule<'s, Option<Self::Answer>, R>;

    /// Whether the walk reads a part.
    fn enters(&self, part: &Part<R::Unknown>) -> bool;

    /// Which constructors of a `type` at its arguments the walk reads,
    /// by number: by default every one. A property of what a value holds
    /// in memory reads only those that can be built, as the layout does.
    ///
    /// # Errors
    ///
    /// What the rules it reads refuse.
    fn constructors_read(
        &mut self,
        check: &mut Check<'s, R>,
        node: RigidNode,
    ) -> Rule<'s, Option<Vec<bool>>, R> {
        let _ = (check, node);
        Ok(None)
    }

    /// The answer a part the walk enters adds to its whole: by default
    /// that of its type.
    ///
    /// # Errors
    ///
    /// What the walk of the part refuses.
    fn part(
        &mut self,
        check: &mut Check<'s, R>,
        part: &Part<R::Unknown>,
    ) -> Rule<'s, Self::Answer, R>
    where
        Self: Sized,
    {
        check.walk(self, part.type_)
    }

    /// The whole, with the answer of one more part.
    fn join(&self, whole: Self::Answer, part: Self::Answer) -> Self::Answer;

    /// What two branches of a `match` that waits give together: by
    /// default, what the two parts of a whole would.
    fn across(&self, one: Self::Answer, other: Self::Answer) -> Self::Answer {
        self.join(one, other)
    }

    /// What two constructors of a `type` give together, each the join of
    /// its fields from `start`: by default, what the two parts of a whole
    /// would, so that a property that does not tell constructors apart
    /// reads the fields of all of them as one whole.
    fn either(&self, one: Self::Answer, other: Self::Answer) -> Self::Answer {
        self.join(one, other)
    }

    /// The answer of a `type` at its arguments, from what its fields gave.
    ///
    /// # Errors
    ///
    /// What the rules it reads refuse.
    fn of_former(
        &mut self,
        check: &mut Check<'s, R>,
        node: RigidNode,
        fields: Self::Answer,
    ) -> Rule<'s, Self::Answer, R> {
        let _ = (check, node);
        Ok(fields)
    }

    /// Whether no later part can change the answer.
    fn settled(&self, answer: Self::Answer) -> bool;

    /// The answer kept in the memo, where the property is kept.
    fn kept(&self, answer: Self::Answer) -> Option<Kept>;

    /// An answer the memo kept.
    fn unkept(&self, kept: Kept) -> Option<Self::Answer>;

    /// Whether an answer of an argument tells the `type` it is given to
    /// the same answer as another with that answer. A property whose
    /// answer says less than what it found, as the reach of a mask, reads
    /// such a `type` again.
    fn by_answer(&self, answer: Self::Answer) -> bool {
        let _ = answer;
        true
    }

    /// Whether the walk records the variables it makes for the parts it
    /// enters (`Walking::made`): a `type` met again where its arguments
    /// differ only in which of them they name is then the one read
    /// (`renamed_alike`).
    fn records(&self) -> bool {
        false
    }
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// Runs a walk, and gives with its answer the variables it made for
    /// the binders and the fields it entered, each field with its
    /// place: they are no part of what the walk around it made. The one
    /// place those variables are cut back.
    pub(crate) fn walked_made<T>(
        &mut self,
        walk: impl FnOnce(&mut Self) -> T,
    ) -> (T, MadeInside<R::Unknown>) {
        let made = self.walking.made.len();
        let answer = walk(self);
        let inside = self.walking.made.split_off(made);
        (answer, inside)
    }

    /// Says that the answer being read is not final where `when`: it
    /// read a `type` of the block in work that lacks constructors, or a
    /// kind that is the least so far.
    pub(crate) fn not_final(&mut self, when: bool) {
        self.walking.unwhole |= when;
    }

    /// What `walk` answers, and whether it is final: whether no class it
    /// read was found from a `type` that lacks constructors or from a
    /// kind that is the least so far. What is read around it is told
    /// nothing of it.
    pub fn answered<T>(
        &mut self,
        walk: impl FnOnce(&mut Self) -> T,
    ) -> crate::rules::class::Answered<T> {
        use crate::rules::class::Answered;
        let before = std::mem::replace(&mut self.walking.unwhole, false);
        let value = walk(self);
        if std::mem::replace(&mut self.walking.unwhole, before) {
            Answered::NotFinal(value)
        } else {
            Answered::Final(value)
        }
    }
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// The shape of a type at its weak head, and the type there.
    ///
    /// # Errors
    ///
    /// `NotAType` for what is no type.
    pub(crate) fn shape_of(&mut self, type_: Value<R::Unknown>) -> Rule<'s, Shaped<R::Unknown>, R> {
        let type_ = self.weak_head(type_)?;
        if let Some(unknown) = self.state.flexible(type_) {
            return Ok((type_, Shape::Unknown(unknown)));
        }
        let shape = match type_ {
            Value::Sort(..) => Shape::Sort,
            Value::FunctionType(closure) => Shape::Function(closure),
            Value::Over(_) => Shape::Row,
            Value::TupleType(closure) => Shape::Tuple(closure),
            Value::Rigid(rigid) => {
                let node = self.state.region.rigids[rigid.0];
                match self.state.declaration(&self.run, node.global(), Read::Kind) {
                    Some(Declaration::Former { .. }) => Shape::Former(node),
                    Some(Declaration::External { polarities, .. }) => {
                        Shape::Declared(node, polarities)
                    }
                    Some(Declaration::Declared { .. }) | None => Shape::Ahead(node),
                    // A member with a body, or a constructor, is no type.
                    Some(_) => return Err(self.refuse(type_, Wrong::NotAType)),
                }
            }
            Value::Neutral(neutral)
                if matches!(
                    self.state.region.neutrals[neutral.0].elimination,
                    Some(Elimination::Match(_))
                ) =>
            {
                Shape::Branches(neutral)
            }
            Value::Local(_) | Value::Neutral(_) => Shape::Waiting,
            other => return Err(self.refuse(other, Wrong::NotAType)),
        };
        Ok((type_, shape))
    }

    /// Each part of a type of a shape, in order, each after the first
    /// under a new variable for those before it, until `each` says the
    /// walk is done. The answer is whether it said so. A `match` that
    /// waits, and a shape with no part, give none.
    ///
    /// # Errors
    ///
    /// What `each` refuses, and the bound of the check.
    pub(crate) fn each_part(
        &mut self,
        shape: Shape<R::Unknown>,
        each: &mut EachPart<'_, 's, R>,
    ) -> Rule<'s, bool, R> {
        match shape {
            Shape::Function(closure) => {
                let mut telescope = self.telescope_of(closure)?;
                while telescope.given() < telescope.count() {
                    let mark = self.next_binder(&telescope)?.mark;
                    let type_ = self.parameter(&telescope)?;
                    let variable = self.state.region.local(type_);
                    let part = Part {
                        type_,
                        polarity: Polarity::Negative,
                        mark,
                        of_a_sort: true,
                        variable: Some(variable),
                        place: None,
                    };
                    if each(self, part)? {
                        return Ok(true);
                    }
                    self.give(&mut telescope, variable)?;
                }
                let result = self.result(&telescope)?;
                let part = Part {
                    type_: result,
                    polarity: Polarity::Positive,
                    mark: None,
                    of_a_sort: true,
                    variable: None,
                    place: None,
                };
                each(self, part)
            }
            Shape::Tuple(closure) => {
                let telescope = self.telescope_of(closure)?;
                self.each_field(telescope, None, each)
            }
            Shape::Former(node) => {
                let constructors = self.state.constructor_mentions(&self.run, node.mention);
                for (number, constructor) in constructors.into_iter().enumerate() {
                    let of = Some((node.global(), number as u32));
                    if let (Some(telescope), _) = self.fields_of(node, constructor)?
                        && self.each_field(telescope, of, each)?
                    {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Shape::Declared(node, polarities) => {
                let given = node.arguments.unwrap_or(Arguments::NONE);
                if given.count == 0 {
                    return Ok(false);
                }
                let declared = self.state.declared_type(&self.run, node.mention)?;
                let mut telescope = self.telescope(declared)?;
                for position in 0..given.count {
                    let binder = self.parameter(&telescope)?;
                    let value = self
                        .state
                        .region
                        .value(given.start + position)
                        .ok_or(Wrong::Malformed)?;
                    let of_a_sort = matches!(self.weak_head(binder)?, Value::Sort(..));
                    let polarity = if of_a_sort {
                        polarities.of(position)
                    } else {
                        Polarity::Mixed
                    };
                    let part = Part {
                        type_: value,
                        polarity,
                        mark: None,
                        of_a_sort,
                        variable: None,
                        place: None,
                    };
                    if each(self, part)? {
                        return Ok(true);
                    }
                    self.give(&mut telescope, value)?;
                }
                Ok(false)
            }
            Shape::Sort
            | Shape::Row
            | Shape::Ahead(_)
            | Shape::Branches(_)
            | Shape::Waiting
            | Shape::Unknown(_) => Ok(false),
        }
    }

    /// Each field a telescope has left, `Contained` with its mark, each under
    /// a new variable for those before it; of a constructor `of`, with
    /// its place.
    pub(crate) fn each_field(
        &mut self,
        telescope: crate::rules::typing::Telescope,
        of: Option<(Global, u32)>,
        each: &mut EachPart<'_, 's, R>,
    ) -> Rule<'s, bool, R> {
        let chosen = self.walking.chosen.len();
        let done = self.each_field_chosen(telescope, of, each);
        self.walking.chosen.truncate(chosen);
        done
    }

    /// `each_field`, each variable kept chosen as it is made.
    fn each_field_chosen(
        &mut self,
        mut telescope: crate::rules::typing::Telescope,
        of: Option<(Global, u32)>,
        each: &mut EachPart<'_, 's, R>,
    ) -> Rule<'s, bool, R> {
        let mut number = 0;
        while telescope.given() < telescope.count() {
            let mark = self.next_binder(&telescope)?.mark;
            let type_ = self.parameter(&telescope)?;
            let variable = self.state.region.local(type_);
            self.walking.chosen.push(variable);
            let part = Part {
                type_,
                polarity: Polarity::Contained,
                mark,
                of_a_sort: true,
                variable: Some(variable),
                place: of.map(|(former, constructor)| (former, constructor, number)),
            };
            if each(self, part)? {
                return Ok(true);
            }
            number += 1;
            self.give(&mut telescope, variable)?;
        }
        Ok(false)
    }

    /// The answer of a property of a type.
    ///
    /// # Errors
    ///
    /// The unknown the type waits on, `NotAType` for what is no type,
    /// what the property refuses, and the bound of the check.
    pub(crate) fn walk<P: Property<'s, R>>(
        &mut self,
        property: &mut P,
        type_: Value<R::Unknown>,
    ) -> Rule<'s, P::Answer, R> {
        self.walk_from(property, type_)
    }

    /// Whether a value names a field a walk in work bound, or a piece of
    /// one, and whether it names any other variable or an unknown.
    fn names_of_walk(&mut self, value: Value<R::Unknown>) -> Result<(bool, bool), Wrong> {
        let mut met = Vec::new();
        let mut unknown = false;
        let mut sought = |found: Met<R::Unknown>| {
            match found {
                Met::Local(local) => met.push(local),
                Met::Unknown(_) => unknown = true,
                Met::Global(_) => {}
            }
            false
        };
        let mut walk = MentionsWalk::new(&mut sought);
        self.mentions(&mut walk, value, false)?;
        // A local with a value is read through it.
        let (mut chosen, mut other) = (false, unknown);
        for local in met {
            if self.state.region.locals[local.0].value.is_some() {
                continue;
            }
            if self.walking.chosen.contains(&Value::Local(local)) {
                chosen = true;
            } else {
                other = true;
            }
        }
        Ok((chosen, other))
    }

    /// Whether a value names a field a walk in work bound, or a piece of
    /// one.
    fn names_chosen(&mut self, value: Value<R::Unknown>) -> Result<bool, Wrong> {
        Ok(self.names_of_walk(value)?.0)
    }

    /// Whether a value names fields a walk in work bound, or pieces of
    /// them, and no other variable and no unknown.
    pub(crate) fn names_only_chosen(&mut self, value: Value<R::Unknown>) -> Result<bool, Wrong> {
        Ok(self.names_of_walk(value)? == (true, false))
    }

    fn walk_from<P: Property<'s, R>>(
        &mut self,
        property: &mut P,
        type_: Value<R::Unknown>,
    ) -> Rule<'s, P::Answer, R> {
        let (type_, shape) = self.shape_of(type_)?;
        let asked = property.asked();
        let floor = self.state.region.walk_floor();
        let keeps = property.kept(property.assumed()).is_some();
        if keeps
            && self.state.shortcuts.kept
            && let Some(kept) = self.state.region.walked.get_since((asked, type_), floor)
            && let Some(answer) = property.unkept(kept)
        {
            return Ok(answer);
        }
        let depth = self.walking.inside.len();
        let before = std::mem::replace(&mut self.walking.unwhole, false);
        let found = self.nested(|check| check.walk_shape(property, type_, shape));
        let unwhole = std::mem::replace(&mut self.walking.unwhole, before);
        self.walking.unwhole |= unwhole;
        let answer = found?;
        if self.walking.leaned >= depth {
            self.walking.leaned = usize::MAX;
            if !unwhole && let Some(kept) = property.kept(answer) {
                self.state
                    .region
                    .walked
                    .insert_since((asked, type_), kept, floor);
            }
        }
        Ok(answer)
    }

    fn walk_shape<P: Property<'s, R>>(
        &mut self,
        property: &mut P,
        type_: Value<R::Unknown>,
        shape: Shape<R::Unknown>,
    ) -> Rule<'s, P::Answer, R> {
        if let Some(answer) = property.leaf(self, type_, shape)? {
            return Ok(answer);
        }
        match shape {
            Shape::Former(node) => self.walk_former(property, node),
            Shape::Branches(neutral) => self.walk_branches(property, type_, neutral),
            _ => self.walk_parts(property, shape),
        }
    }

    /// The answer of a `type` at its arguments by its fields, with the
    /// rules of a `type` met again (the head of this module).
    ///
    /// # Errors
    ///
    /// What the property refuses, and the bound of the check.
    pub(crate) fn walk_former<P: Property<'s, R>>(
        &mut self,
        property: &mut P,
        node: RigidNode,
    ) -> Rule<'s, P::Answer, R> {
        let own = self.state.own(node.global());
        self.walking.unwhole |= own && !self.run.former_whole(node.global().member);
        let asked = property.asked();
        for at in 0..self.walking.inside.len() {
            let (met, Inside::Former(global, arguments, made)) = self.walking.inside[at] else {
                continue;
            };
            if met == asked
                && self.state.same_global(global, node.global())
                && self.walked_again(property, arguments, made, node)?
            {
                self.walking.leaned = self.walking.leaned.min(at);
                return Ok(property.cycle());
            }
        }
        let depth = self.walking.inside.len();
        let made = self.walking.made.len();
        self.walking
            .inside
            .push((asked, Inside::Former(node.global(), node.arguments, made)));
        let fields = self.walk_parts(property, Shape::Former(node));
        self.walking.inside.truncate(depth);
        if self.walking.leaned >= depth {
            self.walking.leaned = usize::MAX;
        }
        property.of_former(self, node, fields?)
    }

    /// The answer the parts of a shape give. A `type` is read
    /// constructor by constructor, those the property reads
    /// (`constructors_read`), a constructor of no field among them:
    /// the fields of each joined from `start`, and the constructors
    /// joined by `either`. A `type` of no constructor gives `start`.
    fn walk_parts<P: Property<'s, R>>(
        &mut self,
        property: &mut P,
        shape: Shape<R::Unknown>,
    ) -> Rule<'s, P::Answer, R> {
        let Shape::Former(node) = shape else {
            let mut whole = property.start(shape);
            self.each_part(shape, &mut |check, part| {
                check.join_part(property, &mut whole, part)
            })?;
            return Ok(whole);
        };
        let constructors = self.state.constructor_mentions(&self.run, node.mention);
        let read = property.constructors_read(self, node)?;
        let mut sum: Option<P::Answer> = None;
        for (number, constructor) in constructors.into_iter().enumerate() {
            if read
                .as_ref()
                .is_some_and(|read| !read.get(number).copied().unwrap_or(true))
            {
                continue;
            }
            let mut product = property.start(shape);
            if let (Some(telescope), _) = self.fields_of(node, constructor)? {
                let of = Some((node.global(), number as u32));
                self.each_field(telescope, of, &mut |check, part| {
                    check.join_part(property, &mut product, part)
                })?;
            }
            let joined = sum.map_or(product, |sum| property.either(sum, product));
            sum = Some(joined);
            if property.settled(joined) {
                break;
            }
        }
        Ok(sum.unwrap_or_else(|| property.start(shape)))
    }

    /// Joins the answer of a part to a whole, where the property enters
    /// the part: whether no later part can change the whole.
    fn join_part<P: Property<'s, R>>(
        &mut self,
        property: &mut P,
        whole: &mut P::Answer,
        part: Part<R::Unknown>,
    ) -> Rule<'s, bool, R> {
        if property.records()
            && let Some(variable) = part.variable
        {
            self.walking.made.push((variable, part.place));
        }
        if !property.enters(&part) {
            return Ok(false);
        }
        let answer = property.part(self, &part)?;
        *whole = property.join(*whole, answer);
        Ok(property.settled(*whole))
    }

    /// The answer of a `match` that waits: what each branch gives, read
    /// under the refinement of a scrutinee that is a variable, joined. A
    /// branch that is the same `match` again adds nothing, and a `match`
    /// whose scrutinee is of no `type` is read as a value that waits.
    fn walk_branches<P: Property<'s, R>>(
        &mut self,
        property: &mut P,
        type_: Value<R::Unknown>,
        neutral: Neutral<R::Unknown>,
    ) -> Rule<'s, P::Answer, R> {
        let node = self.state.region.neutrals[neutral.0];
        let Some(Elimination::Match(closure)) = node.elimination else {
            return Err(Wrong::Malformed.into());
        };
        let closure = self.state.region.closures[closure.0];
        let asked = property.asked();
        let again = self.walking.inside.iter().any(|&(met, inside)| {
            met == asked
                && matches!(inside, Inside::Match(other) if self.state.same_term(other, closure))
        });
        let former = match node.eliminated() {
            Some(scrutinee) => match self.matched_type(scrutinee)? {
                Some(scrutinee_type) => match self.weak_head(scrutinee_type)? {
                    Value::Rigid(former) => Some((scrutinee, self.state.region.rigids[former.0])),
                    _ => None,
                },
                None => None,
            },
            None => None,
        };
        let Some((scrutinee, former)) = former.filter(|_| !again) else {
            return match property.leaf(self, type_, Shape::Waiting)? {
                Some(answer) => Ok(answer),
                None => Ok(property.assumed()),
            };
        };
        let variable = match self.force(scrutinee)? {
            Value::Local(local) if self.local_value(local).is_none() => Some(local),
            _ => None,
        };
        // A scrutinee made of a field the walk bound is a value whoever
        // builds the type chooses: the `match` is each branch, as the
        // constructors of a `type` are.
        let chosen = self.names_chosen(scrutinee)?;
        let constructors = self.state.constructor_mentions(&self.run, former.mention);
        let (written, default) = self.state.match_branches(&self.run, closure)?;
        type Branch<U> = (Arm, Vec<Value<U>>, Option<Value<U>>);
        let mut arms: Vec<Branch<R::Unknown>> = Vec::new();
        for (number, _) in written {
            let constructor = *constructors.get(number as usize).ok_or(Wrong::Malformed)?;
            let constructed = self.constructed(former, constructor, closure.environment)?;
            let bound: Vec<Value<R::Unknown>> = constructed
                .fields
                .into_iter()
                .map(|field| field.0)
                .collect();
            if property.records() {
                self.walking
                    .made
                    .extend(bound.iter().map(|&variable| (variable, None)));
            }
            arms.push((Arm::Constructor(number), bound, Some(constructed.value)));
        }
        if default {
            arms.push((Arm::Default, Vec::new(), None));
        }
        self.walking.inside.push((asked, Inside::Match(closure)));
        let mut whole: Option<P::Answer> = None;
        let mut outcome = Ok(());
        for (arm, bound, value) in arms {
            let before = self.state.region.refined();
            if let (Some(local), Some(value)) = (variable, value) {
                self.state.region.refine(local, value);
            }
            // The pieces of a value chosen are chosen.
            let pieces = self.walking.chosen.len();
            if chosen {
                self.walking.chosen.extend(bound.iter().copied());
            }
            let branch = self.branch_answer(property, closure, arm, &bound);
            self.walking.chosen.truncate(pieces);
            self.state.region.restore(before);
            // A branch that is the same `match` again is, over a value
            // whoever builds the type chooses, a value further on, not the
            // same: it is what the walk assumes until it knows.
            let branch = match branch {
                Ok(None) if chosen => Ok(Some(property.assumed())),
                branch => branch,
            };
            match branch {
                Ok(None) => {}
                Ok(Some(answer)) => {
                    let joined = whole.map_or(answer, |whole| match chosen {
                        true => property.either(whole, answer),
                        false => property.across(whole, answer),
                    });
                    whole = Some(joined);
                    if property.settled(joined) {
                        break;
                    }
                }
                Err(refusal) => {
                    outcome = Err(refusal);
                    break;
                }
            }
        }
        self.walking.inside.pop();
        match outcome {
            // A branch read outside the refinement it is checked under,
            // where the scrutinee is no variable, may hold a value whose
            // type only that refinement gives: what the sort of the `match`
            // says bounds every branch.
            Err(Refusal::Wrong(Wrong::NotAType)) => {
                return match property.leaf(self, type_, Shape::Waiting)? {
                    Some(answer) => Ok(answer),
                    None => Ok(property.assumed()),
                };
            }
            outcome => outcome?,
        }
        Ok(whole.unwrap_or_else(|| property.assumed()))
    }

    /// The answer of one branch of a `match`, none where it is the same
    /// `match` again.
    fn branch_answer<P: Property<'s, R>>(
        &mut self,
        property: &mut P,
        closure: ClosureNode,
        arm: Arm,
        bound: &[Value<R::Unknown>],
    ) -> Rule<'s, Option<P::Answer>, R> {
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
        Ok(Some(self.walk(property, branch)?))
    }

    /// Whether a `type` met at `node` inside its reading at `before` is
    /// the one read there (the head of this module): at each parameter
    /// the two arguments convert, or are two types with the same final
    /// answer of the property, where the mention did not come from the
    /// arguments above it.
    fn walked_again<P: Property<'s, R>>(
        &mut self,
        property: &mut P,
        before: Option<Arguments>,
        made: usize,
        node: RigidNode,
    ) -> Rule<'s, bool, R> {
        if property.records() && self.renamed_alike(before, node, made)? {
            return Ok(true);
        }
        let parameters = self.state.parameters(&self.run, node.global())?;
        let (before, now) = (
            before.unwrap_or(Arguments::NONE),
            node.arguments.unwrap_or(Arguments::NONE),
        );
        let count = before.count.min(parameters);
        if count != now.count.min(parameters) {
            return Ok(false);
        }
        let argument = |check: &Self, arguments: Arguments, position: u32| {
            check
                .state
                .region
                .value(arguments.start + position)
                .ok_or(Wrong::Malformed)
        };
        let mut differ = Vec::new();
        let mut within = true;
        for position in 0..count {
            let (above, below) = (
                argument(self, before, position)?,
                argument(self, now, position)?,
            );
            if self.convert(above, below)? != Conversion::Equal {
                differ.push((above, below));
            }
            if within && !self.occurs_within(below, above)? {
                within = false;
            }
        }
        if differ.is_empty() {
            return Ok(true);
        }
        // A mention made of the arguments above it came from them, and is
        // read again: it ends, since each is smaller.
        if within || self.walking.comparing {
            return Ok(false);
        }
        for (above, below) in differ {
            let (Some(one), Some(other)) = (
                self.final_answer(property, above)?,
                self.final_answer(property, below)?,
            ) else {
                return Ok(false);
            };
            if one != other || !property.by_answer(one) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether a `type` met at `node` is the one met before at `before`
    /// but for which variables of the walk its arguments name: each
    /// variable made since, a field of a constructor, renamed to the one
    /// made before it at the same field, the two of one type and the
    /// renaming one to one on what is met now. Both are then one
    /// statement over a field, read once (`language/proofs.md`, Depth:
    /// "where its parameters differ only in which binders inside the type
    /// they name"). O(the variables made since, and the arguments).
    fn renamed_alike(
        &mut self,
        before: Option<Arguments>,
        node: RigidNode,
        opened: usize,
    ) -> Rule<'s, bool, R> {
        let parameters = self.state.parameters(&self.run, node.global())?;
        let now = node.arguments.unwrap_or(Arguments::NONE);
        let mut arguments = Vec::with_capacity(now.count.min(parameters) as usize);
        for position in 0..now.count.min(parameters) {
            let argument = self.state.region.value(now.start + position);
            arguments.push(argument.ok_or(Wrong::Malformed)?);
        }
        let opened = opened.min(self.walking.made.len());
        // The variables made since that what is met now names, each with
        // the one made before at the same field.
        let mut renamed: Vec<Renamed<R::Unknown>> = Vec::new();
        for at in opened..self.walking.made.len() {
            let (variable, place) = self.walking.made[at];
            let (Value::Local(local), Some(place)) = (variable, place) else {
                continue;
            };
            let mut named = false;
            for &argument in &arguments {
                named |= self.names_local(argument, local)?;
            }
            if !named {
                continue;
            }
            let earlier = self.walking.made[..opened].iter().rev().find(|(_, at)| {
                at.is_some_and(|(former, constructor, field)| {
                    (constructor, field) == (place.1, place.2)
                        && self.state.same_global(former, place.0)
                })
            });
            let Some(&(earlier, _)) = earlier else {
                return Ok(false);
            };
            if renamed.iter().any(|&(_, to)| to == earlier) {
                return Ok(false);
            }
            renamed.push((local, earlier));
        }
        if renamed.is_empty() {
            return Ok(false);
        }
        // One to one: what is met now names none of the variables the
        // renaming gives.
        for &(_, earlier) in &renamed {
            let Value::Local(earlier) = earlier else {
                return Ok(false);
            };
            for &argument in &arguments {
                if self.names_local(argument, earlier)? {
                    return Ok(false);
                }
            }
        }
        let outer = self.state.region.refined();
        for &(local, earlier) in &renamed {
            self.state.region.refine(local, earlier);
        }
        let alike = (|| {
            for &(local, earlier) in &renamed {
                let type_ = self.state.region.locals[local.0].type_;
                let Value::Local(earlier) = earlier else {
                    return Ok(false);
                };
                let earlier_type = self.state.region.locals[earlier.0].type_;
                if self.convert(type_, earlier_type)? != Conversion::Equal {
                    return Ok(false);
                }
            }
            self.same_arguments(before, node.arguments, parameters)
        })();
        self.state.region.restore(outer);
        Ok(alike?)
    }

    /// The answer of a property of an argument, where it is a type whose
    /// answer is final and rests on no type still being read; none
    /// otherwise. Nothing it finds is kept beyond its own answers.
    fn final_answer<P: Property<'s, R>>(
        &mut self,
        property: &mut P,
        argument: Value<R::Unknown>,
    ) -> Rule<'s, Option<P::Answer>, R> {
        let leaned = std::mem::replace(&mut self.walking.leaned, usize::MAX);
        let unwhole = std::mem::replace(&mut self.walking.unwhole, false);
        self.walking.comparing = true;
        let found = self.walk(property, argument);
        self.walking.comparing = false;
        let rests = self.walking.leaned != usize::MAX || self.walking.unwhole;
        self.walking.leaned = leaned;
        self.walking.unwhole = unwhole;
        match found {
            Ok(answer) if !rests && property.by_answer(answer) => Ok(Some(answer)),
            Ok(_) | Err(Refusal::Stuck(_) | Refusal::Wrong(Wrong::NotAType)) => Ok(None),
            Err(wrong) => Err(wrong),
        }
    }

    /// Whether `part` converts with `whole` or with a type inside it: an
    /// argument of a former, or the type of a field of a tuple type, at
    /// any depth. O(the nodes of `whole`, each a conversion), on a stack
    /// of its own.
    pub(crate) fn occurs_within(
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
}

/// Whether a value of a type may hold a code address
/// (`language/compilation.md`, Declared functions): a function type that
/// runs is one, and a field, or a `contained` argument of a declared former,
/// held other than `ghost` holds what its type holds. A type that waits
/// holds none: the call that gives it a function is itself no term where
/// the function is not known.
pub(crate) struct HoldsCode;

impl<'s, R: Run<'s>> Property<'s, R> for HoldsCode {
    type Answer = bool;

    fn asked(&self) -> Asked {
        Asked::Code
    }

    fn assumed(&self) -> bool {
        false
    }

    fn leaf(
        &mut self,
        check: &mut Check<'s, R>,
        _: Value<R::Unknown>,
        shape: Shape<R::Unknown>,
    ) -> Rule<'s, Option<bool>, R> {
        Ok(match shape {
            Shape::Function(closure) => {
                let node = check.state.region.closures[closure.0];
                Some(check.kind_read(node)? == luminus_terms::Kind::Runs)
            }
            Shape::Tuple(_) | Shape::Former(_) | Shape::Declared(..) => None,
            Shape::Sort
            | Shape::Row
            | Shape::Ahead(_)
            | Shape::Branches(_)
            | Shape::Waiting
            | Shape::Unknown(_) => Some(false),
        })
    }

    fn enters(&self, part: &Part<R::Unknown>) -> bool {
        part.polarity == Polarity::Contained && part.mark != Some(Class::Ghost)
    }

    fn join(&self, whole: bool, part: bool) -> bool {
        whole || part
    }

    fn settled(&self, answer: bool) -> bool {
        answer
    }

    fn kept(&self, answer: bool) -> Option<Kept> {
        Some(Kept::Holds(answer))
    }

    fn unkept(&self, kept: Kept) -> Option<bool> {
        match kept {
            Kept::Holds(answer) => Some(answer),
            Kept::Class(_) | Kept::Built(_) => None,
        }
    }
}

/// A declared former the rules look for in a type.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Sought {
    /// The mark of a cell in the frame (`language/memory.md`, Locals with
    /// an address), which leaves the frame only by `end_cell`.
    Frame,
    /// The token of an invariant that is open (`language/concurrency.md`,
    /// Invariants), which only tracked functions pass on.
    Opened,
}

/// Whether a value of a type holds a declared former: the type is one,
/// or a field, or a `contained` argument of a declared former, holds one.
pub(crate) struct Holds(pub(crate) Sought);

impl<'s, R: Run<'s>> Property<'s, R> for Holds {
    type Answer = bool;

    fn asked(&self) -> Asked {
        Asked::Holds(self.0)
    }

    fn assumed(&self) -> bool {
        false
    }

    fn leaf(
        &mut self,
        check: &mut Check<'s, R>,
        type_: Value<R::Unknown>,
        shape: Shape<R::Unknown>,
    ) -> Rule<'s, Option<bool>, R> {
        Ok(match shape {
            Shape::Declared(..)
                if check.known_head(type_)?
                    == Some(match self.0 {
                        Sought::Frame => luminus_terms::Known::Frame,
                        Sought::Opened => luminus_terms::Known::Opened,
                    }) =>
            {
                Some(true)
            }
            Shape::Tuple(_) | Shape::Former(_) | Shape::Declared(..) => None,
            Shape::Sort
            | Shape::Function(_)
            | Shape::Row
            | Shape::Ahead(_)
            | Shape::Branches(_)
            | Shape::Waiting
            | Shape::Unknown(_) => Some(false),
        })
    }

    fn enters(&self, part: &Part<R::Unknown>) -> bool {
        part.polarity == Polarity::Contained
    }

    fn join(&self, whole: bool, part: bool) -> bool {
        whole || part
    }

    fn settled(&self, answer: bool) -> bool {
        answer
    }

    fn kept(&self, answer: bool) -> Option<Kept> {
        Some(Kept::Holds(answer))
    }

    fn unkept(&self, kept: Kept) -> Option<bool> {
        match kept {
            Kept::Holds(answer) => Some(answer),
            Kept::Class(_) | Kept::Built(_) => None,
        }
    }
}

/// Whether a value of a type holds a function type that runs with what is
/// chosen at compile time, a key or a binder whose type is a sort or a
/// family of types (`language/values.md`, What is chosen at compile
/// time): such a function has no value in the program. A field, or a
/// `contained` argument of a declared former, held other than `ghost` holds
/// what its type holds. A type that waits holds none here; the kernel
/// reads it again where its kind is stated.
pub(crate) struct HoldsChosen;

impl<'s, R: Run<'s>> Property<'s, R> for HoldsChosen {
    type Answer = bool;

    fn asked(&self) -> Asked {
        Asked::Chosen
    }

    fn assumed(&self) -> bool {
        false
    }

    fn leaf(
        &mut self,
        check: &mut Check<'s, R>,
        _: Value<R::Unknown>,
        shape: Shape<R::Unknown>,
    ) -> Rule<'s, Option<bool>, R> {
        Ok(match shape {
            Shape::Function(closure) => {
                let node = check.state.region.closures[closure.0];
                Some(
                    check.kind_read(node)? == luminus_terms::Kind::Runs
                        && check.chooses_at_compile_time(closure)?,
                )
            }
            Shape::Tuple(_) | Shape::Former(_) | Shape::Declared(..) => None,
            Shape::Sort
            | Shape::Row
            | Shape::Ahead(_)
            | Shape::Branches(_)
            | Shape::Waiting
            | Shape::Unknown(_) => Some(false),
        })
    }

    fn enters(&self, part: &Part<R::Unknown>) -> bool {
        part.polarity == Polarity::Contained && part.mark != Some(Class::Ghost)
    }

    fn join(&self, whole: bool, part: bool) -> bool {
        whole || part
    }

    fn settled(&self, answer: bool) -> bool {
        answer
    }

    fn kept(&self, answer: bool) -> Option<Kept> {
        Some(Kept::Holds(answer))
    }

    fn unkept(&self, kept: Kept) -> Option<bool> {
        match kept {
            Kept::Holds(answer) => Some(answer),
            Kept::Class(_) | Kept::Built(_) => None,
        }
    }
}

//! The walk of a type (`language/theory.md`, What a type is made of): one
//! decomposition of a type into its parts, and one driver that reads a
//! property of a type through them.
//!
//! **The decomposition.** A type at its weak head is one `Shape`: a sort,
//! a function type, a row type, a tuple type, a `type` at its arguments, a
//! declared former, a member of the block declared ahead of its statement,
//! a case that waits, or a value that waits on a variable. Its parts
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
//! before it. The arms of a case that waits are not parts: the driver
//! reads each under the refinement of its scrutinee, and joins them by
//! `across`, as an instance that picks one would. Where the scrutinee is
//! made of a field a walk in work bound (`each_field`), it is a value
//! whoever builds the type chooses: the arms are joined by `either`, as
//! constructors are, and an arm that is the same case again is a further
//! value, which the walk assumes. Over any other scrutinee, an arm that is
//! the same case again, the code of a recursion met at another argument,
//! is not followed: it is read as a case that waits, as the case is
//! where the walk meets it again at its start. So nothing is said of an
//! arm the walk did not read: `2 <= n`, whose `.Successor` arm is the
//! `match` of `NaturalLessOrEqual` again at `n`'s predecessor, waits on
//! `n` and is not shown to have no value (rule 5 of Rules). Agda answers
//! the same where a split is blocked (`Empty.hs`, `checkEmptyType`, "we
//! cannot decide emptiness now"), and Lean refutes a hypothesis only
//! where its cases close (`Contradiction.lean`, `elimEmptyInductive`).
//!
//! **The driver** (`walk`) reads a property through the parts, where the
//! property says which it enters, what it answers at a leaf, and how the
//! answers of the parts make the whole (`Property`): the fields of a
//! constructor by `join`, and the constructors of a `type` by `either`,
//! a sum of products. It owns what every property needs alike:
//!
//! - **the memo**: one memo of the region by the property and the type
//!   value (`Region::walked`), where the property is kept, with what the
//!   walk read (`answers.rs`): an answer that may compute further once
//!   more is known, so one found before a refinement came into force is
//!   not read under it;
//! - **the stack** of the `type`s and the cases being read, of every
//!   property at once (`Check::walking`), so a walk that a property asks
//!   from inside another reading of it, as the class of a function type
//!   asks the class of its binders, meets the types read around it;
//! - **cycles**. A `type` met again inside its own reading at parameters
//!   that convert, or that differ only in which variable of the walk they
//!   name, each made at the same field or binder of a function type as the
//!   one in its place (`renamed_alike`), is answered by the property's
//!   assumption, the identity of how it joins parts: the least answer for
//!   the class and for "holds a code address", the greatest for a
//!   judgment. At other parameters it
//!   is the same assumption where each argument that differs is a type
//!   with the same final answer of the property as the one in its place:
//!   no rule takes a type apart (rule 3 of Rules), so a field reads a type
//!   argument only through the walk of the same property, and the answer
//!   of the `type` follows from those of its type arguments
//!   (`Nest(T)` holding a `Nest((T, T))` is read once). A mention whose
//!   arguments are each a part of those above it came from those
//!   arguments, not from the fields, and is compared by conversion alone.
//!   Any other mention is read again, within the bound of the stack. A
//!   case of the same code met again, where it begins or as one of its
//!   arms, is not read again (above);
//! - **provisional answers**. An answer that leaned on the assumption of a
//!   type further out is not kept, since that type may yet add to it, and
//!   neither is one that read a `type` of the block in work that lacks
//!   constructors (`Check::declare_former`, `Forming`). These are the provisional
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

use crate::layer::Aside as _;
use luminus_terms::Read as _;
use luminus_terms::Unknown;
use luminus_terms::{Class, ConstructorNumber, Declaration, Polarities, Polarity};
use luminus_work::for_rules::WorkForRules;

use crate::layer::Converting;
use crate::types::class::TypeClass;
use crate::types::mentions::{Met, Walk as MentionsWalk};
use crate::value::{
    Arguments, Closure, ClosureNode, Elimination, Global, Local, Neutral, RigidNode, Standing,
    Value,
};
use luminus_work::layer::Nesting;
use luminus_work::run::Rule;
use luminus_work::run::{Refusal, Wrong};

/// A type at its weak head and its shape.
type Shaped = (Value, Shape);

/// What reads each part of a type, and says whether the walk is done.
type EachPart<'e, 's> = dyn FnMut(&mut Converting<'s>, Part) -> Rule<bool> + 'e;

/// A variable the walk made, and the one made before at its field that it
/// stands for.
type Renamed = (Local, Local);

/// A type at its weak head, as a walk of its parts reads it.
#[derive(Clone, Copy, Debug)]
pub enum Shape {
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
    /// A case that waits.
    Branches(Neutral),
    /// A value that waits on a variable: a variable, an application of
    /// one, a projection or a call that does not reduce.
    Waiting,
    /// A value that waits on an unknown of whoever runs the rules.
    Unknown(Unknown),
}

/// Where a variable of the walk is bound in the type: a field, by the
/// former, the number of its constructor and the number of the field; or
/// a binder of a function type, by the term of the function type and the
/// number of the binder. Two variables at one place are one binder of the
/// type, met again (`renamed_alike`).
#[derive(Clone, Copy, Debug)]
pub(super) enum Place {
    Field(Global, ConstructorNumber, u32),
    Binder(ClosureNode, u32),
}

/// A part of a type: its type, the polarity it stands at, and the mark of
/// its binder. An argument of a declared former for a binder that is no
/// sort is a value, and no type (`of_a_sort`). A binder of a function type
/// and a field are read under a new variable (`variable`), a field with its
/// place.
#[derive(Clone, Copy, Debug)]
pub struct Part {
    pub(super) type_: Value,
    pub(super) polarity: Polarity,
    pub(super) mark: Option<Class>,
    pub(super) of_a_sort: bool,
    pub(super) variable: Option<Local>,
    place: Option<Place>,
}

/// Which property a walk reads, for the stack and the memo.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Asked {
    /// Whether a value of the type may hold a code address (`action.rs`).
    Code,
    /// Whether a value of the type holds a declared former the rules
    /// look for (`Sought`).
    Holds(Sought),
    /// Whether a value of the type holds a function type with what is
    /// chosen at compile time (`forms.rs`).
    Chosen,
    /// A judgment read off the type (`judgment.rs`).
    Judgment(crate::types::judgment::Judgment),
    /// The class of the type (`class.rs`).
    Class,
    /// Whether a value of the type can be built (`built.rs`).
    Built,
}

/// An answer the memo keeps.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kept {
    Holds(bool),
    Class(TypeClass),
    Built(crate::types::built::Built),
}

/// What is being read, by every walk at once: a `type` with its
/// arguments and how many variables the walks had made when it was met,
/// or a case, by its sequence and its cursor.
#[derive(Clone, Copy, Debug)]
enum Inside {
    Former(Global, Arguments, usize),
    Case(ClosureNode, u32),
}

/// The state of the walks being read (`Check::walking`).
#[derive(Clone, Debug)]
pub(crate) struct Walking {
    /// What is being read, outermost first, each with the property that
    /// reads it.
    inside: Vec<(Asked, Inside)>,
    /// The fields the walks in work bound, and the pieces a branch bound
    /// of one: the values whoever builds the type read chooses
    /// (`each_field`).
    chosen: Vec<Local>,
    /// The variables made for the binders and the fields a walk that
    /// records them entered, each field with its place (`Property::records`).
    pub(super) made: Vec<(Local, Option<Place>)>,
    /// The heads of `inside` an answer leaned on: one found while
    /// leaning on a head further out is not kept (`Heads`).
    heads: luminus_structures::Heads,
    /// Whether the answers of two arguments are being compared, to tell
    /// whether a type is met again: that comparison nests once, and a
    /// walk begun inside it compares no further.
    comparing: bool,
}

luminus_structures::field_setting!(
    /// The heads an answer leaned on, for the extent of a walk
    /// (`luminus_structures`, `setting.rs`).
    Leaning(luminus_structures::Heads) for ['s, L: crate::layer::ConvertingLayer<'s>] L,
    |check| &mut check.converting().walking.heads
);

luminus_structures::field_setting!(
    /// Whether the answers of two arguments are being compared, for the
    /// extent of a walk (`luminus_structures`, `setting.rs`).
    Comparing(bool) for ['s, L: crate::layer::ConvertingLayer<'s>] L,
    |check| &mut check.converting().walking.comparing
);

impl Default for Walking {
    fn default() -> Self {
        Self::new()
    }
}

impl Walking {
    pub(crate) fn new() -> Self {
        Self {
            inside: Vec::new(),
            chosen: Vec::new(),
            made: Vec::new(),
            heads: luminus_structures::Heads::new(),
            comparing: false,
        }
    }
}

/// A property of a type, read by the driver (`Check::walk`).
pub trait Property<'s> {
    type Answer: Copy + PartialEq;

    /// Which property it is.
    fn asked(&self) -> Asked;

    /// The answer of a cycle and of a type of no part: the identity of
    /// `join`.
    fn assumed(&self) -> Self::Answer;

    /// The answer of a `type` met again inside its own reading: by
    /// default the assumption, the identity of `join`. A property whose
    /// least answer is not that identity says it here.
    ///
    /// # Errors
    ///
    /// What making the value of the `type` refuses.
    fn cycle(&self, check: &mut Converting<'s>, node: RigidNode) -> Result<Self::Answer, Wrong> {
        let _ = (check, node);
        Ok(self.assumed())
    }

    /// The answer the parts of a shape are joined to: by default the
    /// assumption.
    fn start(&self, shape: Shape) -> Self::Answer {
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
        check: &mut Converting<'s>,
        type_: Value,
        shape: Shape,
    ) -> Rule<Option<Self::Answer>>;

    /// Whether the walk reads a part.
    fn enters(&self, part: &Part) -> bool;

    /// Which constructors of a `type` at its arguments the walk reads,
    /// by number: by default every one. A property of what a value holds
    /// in memory reads only those that can be built, as the layout does.
    ///
    /// # Errors
    ///
    /// What the rules it reads refuse.
    fn constructors_read(
        &mut self,
        check: &mut Converting<'s>,
        node: RigidNode,
    ) -> Rule<Option<Vec<bool>>> {
        let _ = (check, node);
        Ok(None)
    }

    /// The answer a part the walk enters adds to its whole: by default
    /// that of its type.
    ///
    /// # Errors
    ///
    /// What the walk of the part refuses.
    fn part(&mut self, check: &mut Converting<'s>, part: &Part) -> Rule<Self::Answer>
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
        check: &mut Converting<'s>,
        node: RigidNode,
        fields: Self::Answer,
    ) -> Rule<Self::Answer> {
        let _ = (check, node);
        Ok(fields)
    }

    /// Whether no later part can change the answer.
    fn settled(&self, answer: Self::Answer) -> bool;

    /// The answer kept in the memo, where the property is kept.
    fn kept(&self, answer: Self::Answer) -> Option<Kept>;

    /// An answer the memo kept of a type.
    fn unkept(&self, kept: Kept, type_: Value) -> Option<Self::Answer>;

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

    /// Enters the comparison of two answers that tells a `type` met
    /// again (`final_answer`), or leaves it, and says whether the walk
    /// was in it. In it a premise that is no judgment is taken to hold
    /// and makes the answer not final (`Values::assume`), so what the walk
    /// finds answers no question asked outside it: it keeps nothing and
    /// reads nothing kept. A conversion or a judgment begun inside it is
    /// a walk of its own, outside it. A property that reads no premise
    /// has no such mode.
    fn comparing(&mut self, comparing: bool) -> bool {
        let _ = comparing;
        false
    }
}

impl<'s> Converting<'s> {
    /// The shape of a type at its weak head, and the type there.
    ///
    /// # Errors
    ///
    /// `NotAType` for what is no type.
    pub(crate) fn shape_of(&mut self, type_: Value) -> Rule<Shaped> {
        let type_ = self.weak_head(type_)?;
        if let Some(unknown) = self.state().flexible(type_) {
            return Ok((type_, Shape::Unknown(unknown)));
        }
        let shape = match type_ {
            Value::Sort(..) => Shape::Sort,
            Value::FunctionType(closure) => Shape::Function(closure),
            Value::Over(_) => Shape::Row,
            Value::TupleType(closure) => Shape::Tuple(closure),
            Value::Rigid(rigid) => {
                let node = self.state().region()[rigid];
                match self.state().declaration(self.work(), node.global()) {
                    Some(Declaration::Former { .. }) => Shape::Former(node),
                    Some(Declaration::External { polarities, .. }) => {
                        Shape::Declared(node, polarities)
                    }
                    Some(Declaration::Declared { .. }) | None => Shape::Ahead(node),
                    // A member with a body, or a constructor, is no type.
                    Some(_) => return Err(Wrong::NotAType.into()),
                }
            }
            Value::Constructed(_) => return Err(Wrong::NotAType.into()),
            Value::Neutral(neutral)
                if self.state().region()[neutral]
                    .elimination()
                    .and_then(Elimination::case)
                    .is_some() =>
            {
                Shape::Branches(neutral)
            }
            Value::Local(_) | Value::Neutral(_) => Shape::Waiting,
            // An unknown at the head is a shape of its own, read above.
            Value::Function(_)
            | Value::Tuple(_)
            | Value::Unknown(_)
            | Value::Suspended(_)
            | Value::Literal(_) => return Err(Wrong::NotAType.into()),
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
    fn each_part(&mut self, shape: Shape, each: &mut EachPart<'_, 's>) -> Rule<bool> {
        match shape {
            Shape::Function(closure) => {
                let node = self.state().region()[closure];
                let mut telescope = self.telescope_of(closure)?;
                while telescope.given() < telescope.count() {
                    let mark = self.next_binder(&telescope)?.mark;
                    let type_ = self.parameter(&telescope)?;
                    let variable = self.state_mut().values().local(type_);
                    let part = Part {
                        type_,
                        polarity: Polarity::Negative,
                        mark,
                        of_a_sort: true,
                        variable: Some(variable),
                        place: Some(Place::Binder(node, telescope.given())),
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
                let constructors = self
                    .state()
                    .constructor_mentions(self.work(), node.mention());
                for (number, constructor) in
                    ConstructorNumber::each(constructors.len()).zip(constructors)
                {
                    let of = Some((node.global(), number));
                    if let (Some(telescope), _) = self.fields_of(node, constructor)?
                        && self.each_field(telescope, of, each)?
                    {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Shape::Declared(node, polarities) => {
                let given = node.given();
                if given.count() == 0 {
                    return Ok(false);
                }
                let declared =
                    self.evaluating(|machine, work| machine.declared_type(work, node.mention()))?;
                let mut telescope = self.telescope(declared)?;
                for position in 0..given.count() {
                    let binder = self.parameter(&telescope)?;
                    let value = self
                        .state()
                        .region()
                        .argument(given, position)
                        .ok_or(Wrong::malformed())?;
                    let of_a_sort = self.settled_head(binder)?.sort_parts().is_some();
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
    pub(super) fn each_field(
        &mut self,
        telescope: crate::types::telescope::Telescope,
        of: Option<(Global, ConstructorNumber)>,
        each: &mut EachPart<'_, 's>,
    ) -> Rule<bool> {
        let chosen = self.walking.chosen.len();
        let done = self.each_field_chosen(telescope, of, each);
        self.walking.chosen.truncate(chosen);
        done
    }

    /// `each_field`, each variable kept chosen as it is made.
    fn each_field_chosen(
        &mut self,
        mut telescope: crate::types::telescope::Telescope,
        of: Option<(Global, ConstructorNumber)>,
        each: &mut EachPart<'_, 's>,
    ) -> Rule<bool> {
        let mut number = 0;
        while telescope.given() < telescope.count() {
            let mark = self.next_binder(&telescope)?.mark;
            let type_ = self.parameter(&telescope)?;
            let variable = self.state_mut().values().local(type_);
            self.walking.chosen.push(variable);
            let part = Part {
                type_,
                polarity: Polarity::Contained,
                mark,
                of_a_sort: true,
                variable: Some(variable),
                place: of.map(|(former, constructor)| Place::Field(former, constructor, number)),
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
    pub(crate) fn walk<P: Property<'s>>(
        &mut self,
        property: &mut P,
        type_: Value,
    ) -> Rule<P::Answer> {
        self.walk_from(property, type_)
    }

    /// Whether a value names a field a walk in work bound, or a piece of
    /// one, and whether it names any other variable or an unknown.
    fn names_of_walk(&mut self, value: Value) -> Result<(bool, bool), Wrong> {
        let mut met = Vec::new();
        let mut unknown = false;
        let mut sought = |found: Met| {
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
            if self.state().region()[local].value().is_some() {
                continue;
            }
            if self.walking.chosen.contains(&local) {
                chosen = true;
            } else {
                other = true;
            }
        }
        Ok((chosen, other))
    }

    /// Whether a value names a field a walk in work bound, or a piece of
    /// one.
    fn names_chosen(&mut self, value: Value) -> Result<bool, Wrong> {
        Ok(self.names_of_walk(value)?.0)
    }

    /// Whether a value names fields a walk in work bound, or pieces of
    /// them, and no other variable and no unknown.
    pub(super) fn names_only_chosen(&mut self, value: Value) -> Result<bool, Wrong> {
        Ok(self.names_of_walk(value)? == (true, false))
    }

    /// Whether a member read where only its declared type is known of it,
    /// declared ahead of its statement or of no class stated yet, is of
    /// the block in work, which gives the rest of it later: what a walk
    /// reads of it then is only the least so far (`Least`), and the read
    /// is noted here, the one place that tells. O(1).
    pub(super) fn known_by_type_alone(&mut self, member: Global) -> bool {
        let own = self.state().own(member);
        if own {
            crate::value::Least::new(()).noted(self.state_mut().values());
        }
        own
    }

    fn walk_from<P: Property<'s>>(&mut self, property: &mut P, type_: Value) -> Rule<P::Answer> {
        // What the weak head of the type read is read for the answer too.
        let start = self.reading_starts();
        let (type_, shape) = self.shape_of(type_)?;
        let asked = property.asked();
        let keeps = property.kept(property.assumed()).is_some();
        if keeps
            && self.limits().tuning.shortcuts.walked
            && let Some(kept) = {
                let (memos, work) = self.memos_and_writer();
                memos
                    .walked
                    .get((asked, type_), |unknown| work.solution(unknown).is_none())
            }
            && let Some(answer) = property.unkept(kept.answer(), type_)
        {
            self.state_mut().values().answer(kept);
            return Ok(answer);
        }
        let depth = self.walking.inside.len();
        let answer = self.nested(|check| check.walk_shape(property, type_, shape))?;
        if let Some(settled) = self.walking.heads.leave(depth)
            && let Some(kept) = property.kept(answer)
        {
            let reads = self.reads_since(start);
            self.conversion_memos
                .walked
                .keep_settled((asked, type_), kept, reads, settled);
        }
        Ok(answer)
    }

    fn walk_shape<P: Property<'s>>(
        &mut self,
        property: &mut P,
        type_: Value,
        shape: Shape,
    ) -> Rule<P::Answer> {
        if let Some(answer) = property.leaf(self, type_, shape)? {
            return Ok(answer);
        }
        match shape {
            Shape::Former(node) => self.walk_former(property, node),
            Shape::Branches(neutral) => self.walk_branches(property, type_, neutral),
            Shape::Sort
            | Shape::Function(_)
            | Shape::Row
            | Shape::Tuple(_)
            | Shape::Declared(..)
            | Shape::Ahead(_)
            | Shape::Waiting
            | Shape::Unknown(_) => self.walk_parts(property, shape),
        }
    }

    /// The answer of a `type` at its arguments by its fields, with the
    /// rules of a `type` met again (the head of this module).
    ///
    /// # Errors
    ///
    /// What the property refuses, and the bound of the check.
    pub(super) fn walk_former<P: Property<'s>>(
        &mut self,
        property: &mut P,
        node: RigidNode,
    ) -> Rule<P::Answer> {
        if let Standing::Least(least) = self.state().former_standing(node.global()) {
            least.noted(self.state_mut().values());
        }
        let asked = property.asked();
        for at in 0..self.walking.inside.len() {
            let (met, Inside::Former(global, arguments, made)) = self.walking.inside[at] else {
                continue;
            };
            if met == asked
                && self.state().same_global(global, node.global())
                && self.walked_again(property, arguments, made, node)?
            {
                self.walking.heads.lean_on(at);
                return Ok(property.cycle(self, node)?);
            }
        }
        let depth = self.walking.inside.len();
        let made = self.walking.made.len();
        self.walking
            .inside
            .push((asked, Inside::Former(node.global(), node.given(), made)));
        let fields = self.walk_parts(property, Shape::Former(node));
        self.walking.inside.truncate(depth);
        // What leaned on this `type` alone is answered here.
        let _ = self.walking.heads.leave(depth);
        property.of_former(self, node, fields?)
    }

    /// The answer the parts of a shape give. A `type` is read
    /// constructor by constructor, those the property reads
    /// (`constructors_read`), a constructor of no field among them:
    /// the fields of each joined from `start`, and the constructors
    /// joined by `either`. A `type` of no constructor gives `start`.
    fn walk_parts<P: Property<'s>>(&mut self, property: &mut P, shape: Shape) -> Rule<P::Answer> {
        let Shape::Former(node) = shape else {
            let mut whole = property.start(shape);
            self.each_part(shape, &mut |check, part| {
                check.join_part(property, &mut whole, part)
            })?;
            return Ok(whole);
        };
        let constructors = self
            .state()
            .constructor_mentions(self.work(), node.mention());
        let read = property.constructors_read(self, node)?;
        let mut sum: Option<P::Answer> = None;
        for (number, constructor) in ConstructorNumber::each(constructors.len()).zip(constructors) {
            if read
                .as_ref()
                .is_some_and(|read| !number.item(read).copied().unwrap_or(true))
            {
                continue;
            }
            let mut product = property.start(shape);
            if let (Some(telescope), _) = self.fields_of(node, constructor)? {
                let of = Some((node.global(), number));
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
    fn join_part<P: Property<'s>>(
        &mut self,
        property: &mut P,
        whole: &mut P::Answer,
        part: Part,
    ) -> Rule<bool> {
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

    /// The answer of a case that waits: what each arm gives, read under
    /// the refinement of a scrutinee that is a variable, joined. An arm
    /// that is the same case again adds nothing, and a case whose
    /// scrutinee is of no `type` is read as a value that waits. The arm
    /// of a constructor is the case taken at its value over new fields,
    /// its branch or the rest of its sequence.
    // tidy(as_it_stands): a scrutinee of no `type` known is read as a value that waits, which the
    // walk answers
    fn walk_branches<P: Property<'s>>(
        &mut self,
        property: &mut P,
        type_: Value,
        neutral: Neutral,
    ) -> Rule<P::Answer> {
        let node = self.state().region()[neutral];
        let Some(elimination) = node.elimination() else {
            return Err(Wrong::malformed().into());
        };
        let Some((stopped, cursor)) = elimination.case() else {
            return Err(Wrong::malformed().into());
        };
        let closure = self.state().region()[stopped];
        let asked = property.asked();
        let again = self.walking.inside.iter().any(|&(met, inside)| {
            met == asked
                && matches!(inside, Inside::Case(other, at)
                    if at == cursor && self.state().same_term(other, closure))
        });
        let former = match node.eliminated() {
            Some(scrutinee) => match self.matched_type(scrutinee)? {
                Some(scrutinee_type) => self
                    .weak_head(scrutinee_type)?
                    .as_it_stands()
                    .member_applied(self.state().region())
                    .map(|former| (scrutinee, former)),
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
        let variable = self
            .force(scrutinee)?
            .as_it_stands()
            .local()
            .filter(|&local| self.local_value(local).is_none());
        // A scrutinee made of a field the walk bound is a value whoever
        // builds the type chooses: the case is each arm, as the
        // constructors of a `type` are.
        let chosen = self.names_chosen(scrutinee)?;
        let constructors = self
            .state()
            .constructor_mentions(self.work(), former.mention());
        let case = self.state().case_arms(self.work(), closure, cursor)?;
        let mut arms: Vec<(Picked, Vec<Local>)> = Vec::new();
        for (number, _) in case.named {
            let constructor = *number.item(&constructors).ok_or(Wrong::malformed())?;
            let constructed = self.constructed(former, constructor, closure.environment())?;
            let bound: Vec<Local> = constructed
                .fields
                .into_iter()
                .map(|field| field.0)
                .collect();
            if property.records() {
                self.walking
                    .made
                    .extend(bound.iter().map(|&variable| (variable, None)));
            }
            arms.push((Picked::Constructor(number, constructed.value), bound));
        }
        if let Some(default) = case.default {
            arms.push((Picked::Default(default), Vec::new()));
        }
        self.walking
            .inside
            .push((asked, Inside::Case(closure, cursor)));
        let mut whole: Option<P::Answer> = None;
        let mut outcome = Ok(());
        for (arm, bound) in arms {
            let before = self.state().region().refined();
            if let (Some(local), Picked::Constructor(_, value)) = (variable, arm) {
                self.refine_local(local, value);
            }
            // The pieces of a value chosen are chosen.
            let pieces = self.walking.chosen.len();
            if chosen {
                self.walking.chosen.extend(bound.iter().copied());
            }
            let branch = self.branch_answer(property, (elimination, closure), arm, bound.len());
            // An arm that is the same case again is, over a value whoever
            // builds the type chooses, a value further on, not the same:
            // it is what the walk assumes until it knows. Over any other
            // scrutinee it is read as a case that waits, where it stands,
            // as one met again at its start is: an arm not read says
            // nothing of what can be built.
            let branch = match branch {
                Ok(Arm::Again(_)) if chosen => Ok(property.assumed()),
                Ok(Arm::Again(again)) => property
                    .leaf(self, again, Shape::Waiting)
                    .map(|leaf| leaf.unwrap_or_else(|| property.assumed())),
                Ok(Arm::Read(answer)) => Ok(answer),
                Err(refusal) => Err(refusal),
            };
            self.walking.chosen.truncate(pieces);
            self.refine_to(before);
            match branch {
                Ok(answer) => {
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
            // An arm read outside the refinement it is checked under,
            // where the scrutinee is no variable, may hold a value whose
            // type only that refinement gives: what the sort of the case
            // says bounds every arm.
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

    /// The answer of one arm of a case, or the arm where it is the same
    /// case again: the case taken at the value of a constructor, or its
    /// default branch.
    // tidy(as_it_stands): a branch read by the walk: a case again is the same `match`, any other
    // value is read as a part
    fn branch_answer<P: Property<'s>>(
        &mut self,
        property: &mut P,
        (elimination, closure): (Elimination, ClosureNode),
        arm: Picked,
        fields: usize,
    ) -> Rule<Arm<P::Answer>> {
        let Some((stopped, cursor)) = elimination.case() else {
            return Err(Wrong::malformed().into());
        };
        let branch = self.evaluating(|machine, work| match arm {
            Picked::Constructor(number, value) => {
                machine.case_taken(work, (stopped, cursor), (number, fields), value)
            }
            Picked::Default(default) => machine.enter_branch(work, closure, default, &[]),
        })?;
        let branch = self.weak_head(branch)?;
        if let Some(neutral) = branch.as_it_stands().neutral()
            && let Some((inner, at)) = self.state().region()[neutral]
                .elimination()
                .and_then(Elimination::case)
        {
            let inner = self.state().region()[inner];
            if at == cursor && self.state().same_term(inner, closure) {
                return Ok(Arm::Again(branch));
            }
        }
        Ok(Arm::Read(self.walk(property, branch)?))
    }

    /// Whether a `type` met at `node` inside its reading at `before` is
    /// the one read there (the head of this module): at each parameter
    /// the two arguments convert, or are two types with the same final
    /// answer of the property, where the mention did not come from the
    /// arguments above it.
    fn walked_again<P: Property<'s>>(
        &mut self,
        property: &mut P,
        before: Arguments,
        made: usize,
        node: RigidNode,
    ) -> Rule<bool> {
        if property.records() && self.renamed_alike(before, node, made)? {
            return Ok(true);
        }
        let parameters = self.state().parameters(self.work(), node.global())?;
        let now = node.given();
        let count = before.count().min(parameters);
        if count != now.count().min(parameters) {
            return Ok(false);
        }
        let argument = |check: &Self, arguments: Arguments, position: u32| {
            check
                .state()
                .region()
                .argument(arguments, position)
                .ok_or(Wrong::malformed())
        };
        let mut differ = Vec::new();
        let mut within = true;
        for position in 0..count {
            let (above, below) = (
                argument(self, before, position)?,
                argument(self, now, position)?,
            );
            if !self.conversion(above, below)?.is_equal() {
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
    /// variable made since, a field of a constructor or a binder of a
    /// function type, renamed to the one made before it at the same place
    /// (`Place`), the two of one type and the renaming one to one on what
    /// is met now. Both are then one statement over a binder inside the
    /// type: "a `type` met again at the same parameters counts once"
    /// (`language/theory.md`, What a type is made of, Cycles), a name of a
    /// binder being no part of what a parameter is. So `Self(y)` in a
    /// field `function (y: T, smaller: less(y, x)) -> Self(y)`, met at a
    /// new `y` at each reading, is read twice and no more.
    /// O(the variables made since, and the arguments).
    fn renamed_alike(&mut self, before: Arguments, node: RigidNode, opened: usize) -> Rule<bool> {
        let parameters = self.state().parameters(self.work(), node.global())?;
        let now = node.given();
        let mut arguments = Vec::with_capacity(now.count().min(parameters) as usize);
        for position in 0..now.count().min(parameters) {
            let argument = self.state().region().argument(now, position);
            arguments.push(argument.ok_or(Wrong::malformed())?);
        }
        let opened = opened.min(self.walking.made.len());
        // The variables made since that what is met now names, each with
        // the one made before at the same place. What is met is read as
        // written, past an unknown it holds (`names_any_through`): an
        // unknown was made before the walk, so no solution of it names a
        // variable the walk made.
        let mut renamed: Vec<Renamed> = Vec::new();
        for at in opened..self.walking.made.len() {
            let (local, place) = self.walking.made[at];
            let Some(place) = place else {
                continue;
            };
            let mut named = false;
            for &argument in &arguments {
                named |= self.names_any_through(argument, &[local], &[])?;
            }
            if !named {
                continue;
            }
            let earlier = self.walking.made[..opened]
                .iter()
                .rev()
                .find(|(_, at)| at.is_some_and(|at| self.same_place(at, place)));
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
            for &argument in &arguments {
                if self.names_any_through(argument, &[earlier], &[])? {
                    return Ok(false);
                }
            }
        }
        let defined: Vec<(Local, Value)> = renamed
            .iter()
            .map(|&(local, earlier)| (local, earlier.into()))
            .collect();
        let defining = crate::layer::Refined::Defining(&defined);
        let alike = luminus_structures::setting::with(self, defining, |check| {
            for &(local, earlier) in &renamed {
                let type_ = check.state().region()[local].type_();
                let earlier_type = check.state().region()[earlier].type_();
                if !check.conversion(type_, earlier_type)?.is_equal() {
                    return Ok(false);
                }
            }
            check.same_arguments(before, node.given(), parameters)
        });
        Ok(alike?)
    }

    /// Whether two places of variables of the walk are one place of the
    /// type. O(1).
    fn same_place(&self, one: Place, other: Place) -> bool {
        match (one, other) {
            (Place::Field(former, constructor, field), Place::Field(other, its, number)) => {
                (constructor, field) == (its, number) && self.state().same_global(former, other)
            }
            (Place::Binder(one, number), Place::Binder(other, its)) => {
                number == its && self.state().same_term(one, other)
            }
            (Place::Field(..), Place::Binder(..)) | (Place::Binder(..), Place::Field(..)) => false,
        }
    }

    /// The answer of a property of an argument, where it is a type whose
    /// answer is final and rests on no type still being read; none
    /// otherwise. Nothing it finds is kept beyond its own answers.
    fn final_answer<P: Property<'s>>(
        &mut self,
        property: &mut P,
        argument: Value,
    ) -> Rule<Option<P::Answer>> {
        // The argument's walk starts with nothing leaned on, and its answer
        // rests on what it leaned on and on what it read that is no final
        // answer, which this answers for.
        let alone = (Leaning(luminus_structures::Heads::new()), Comparing(true));
        let outside = property.comparing(true);
        let mark = self.state().region().finality_mark();
        let (found, leaned) = luminus_structures::setting::with(self, alone, |check| {
            let found = check.walk(property, argument);
            (found, check.walking.heads.leaned())
        });
        let rests = self.state_mut().values().take_not_final(mark) || leaned;
        property.comparing(outside);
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
    // tidy(as_it_stands): whether a part occurs in a value, as written
    fn occurs_within(&mut self, part: Value, whole: Value) -> Rule<bool> {
        let mut work = vec![whole];
        while let Some(at) = work.pop() {
            self.state_mut().step()?;
            if self.conversion(part, at)?.is_equal() {
                return Ok(true);
            }
            let at = self.weak_head(at)?;
            if let Some(node) = at.as_it_stands().application(self.state().region()) {
                let given = node.given();
                for position in 0..given.count() {
                    let argument = self.state().region().argument(given, position);
                    work.push(argument.ok_or(Wrong::malformed())?);
                }
                continue;
            }
            if let Some(closure) = at.as_it_stands().tuple_type() {
                let mut telescope = self.telescope_of(closure)?;
                work.extend(
                    self.open_binders(&mut telescope)?
                        .into_iter()
                        .map(|(type_, _)| type_),
                );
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
pub struct HoldsCode;

impl<'s> Property<'s> for HoldsCode {
    type Answer = bool;

    fn asked(&self) -> Asked {
        Asked::Code
    }

    fn assumed(&self) -> bool {
        false
    }

    fn leaf(&mut self, check: &mut Converting<'s>, _: Value, shape: Shape) -> Rule<Option<bool>> {
        Ok(match shape {
            Shape::Function(closure) => {
                let node = check.state().region()[closure];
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

    fn enters(&self, part: &Part) -> bool {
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

    fn unkept(&self, kept: Kept, _: Value) -> Option<bool> {
        match kept {
            Kept::Holds(answer) => Some(answer),
            Kept::Class(_) | Kept::Built(_) => None,
        }
    }
}

/// A declared former the rules look for in a type.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Sought {
    /// The mark of a cell in the frame (`language/memory.md`, Locals with
    /// an address), which leaves the frame only by `end_cell`.
    Frame,
    /// The token of an invariant that is open (`language/concurrency.md`,
    /// Invariants), which only tracked functions pass on.
    Opened,
}

/// Whether a value of a type holds a declared former: the type is one,
/// or a field, or a `contained` argument of a declared former, holds one.
pub struct Holds(pub Sought);

impl<'s> Property<'s> for Holds {
    type Answer = bool;

    fn asked(&self) -> Asked {
        Asked::Holds(self.0)
    }

    fn assumed(&self) -> bool {
        false
    }

    fn leaf(
        &mut self,
        check: &mut Converting<'s>,
        type_: Value,
        shape: Shape,
    ) -> Rule<Option<bool>> {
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

    fn enters(&self, part: &Part) -> bool {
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

    fn unkept(&self, kept: Kept, _: Value) -> Option<bool> {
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
/// what its type holds. A type that waits holds none here; the rules
/// read it again where its kind is stated.
pub struct HoldsChosen;

impl<'s> Property<'s> for HoldsChosen {
    type Answer = bool;

    fn asked(&self) -> Asked {
        Asked::Chosen
    }

    fn assumed(&self) -> bool {
        false
    }

    fn leaf(&mut self, check: &mut Converting<'s>, _: Value, shape: Shape) -> Rule<Option<bool>> {
        Ok(match shape {
            Shape::Function(closure) => {
                let node = check.state().region()[closure];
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

    fn enters(&self, part: &Part) -> bool {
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

    fn unkept(&self, kept: Kept, _: Value) -> Option<bool> {
        match kept {
            Kept::Holds(answer) => Some(answer),
            Kept::Class(_) | Kept::Built(_) => None,
        }
    }
}

/// An arm of a case a walk reads: the case taken at the value of a
/// constructor, or its default branch.
#[derive(Clone, Copy)]
enum Picked {
    Constructor(ConstructorNumber, Value),
    Default(luminus_terms::Branch),
}

/// What one arm of a case gives: its answer, or the arm, where it is the
/// same case again, which the walk does not read.
enum Arm<A> {
    Read(A),
    Again(Value),
}

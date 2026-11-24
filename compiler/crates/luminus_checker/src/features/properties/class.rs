//! The class of a type (`language/theory.md`, The class), as the walk of
//! its parts reads it (`mod.rs`).
//!
//! A class is two answers: is a value of the type in the program, and is
//! it used once. Each is yes, no, or not known, and the five classes of
//! the language are the answers that are known. An answer not known is
//! what the text calls "counts as": a generic body is checked as if it
//! were yes, and an instance may answer no. So there are no class
//! variables, and the class of an applied type is found on its value.
//!
//! - A sort is `ghost`; a function type `free` where the function runs and
//!   `ghost` otherwise, and a proposition where its result is one.
//! - A tuple type and a `type` that states no class join their fields,
//!   each as its mark holds it, from the least, `ghost`; a tuple type of
//!   propositions is one. A `type` used once that needs a tag is in the
//!   program.
//! - A declared type or former, and a `type` that states its class, have
//!   the class the sort that ends their declared type writes; the
//!   `Array` has that of its items, and is `free` at a length of zero
//!   (`language/memory.md`, Arrays).
//! - A value that waits has what the sort it belongs to selects, and a
//!   `match` that waits what its branches share, with what its sort
//!   selects.
//!
//! A tag (`language/proofs.md`, No size): two constructors of a `type`
//! meet where their result types, over new variables for the parameters
//! and for the fields of both, unify; an equation left open counts as
//! meeting.
//!
//! Time: O(1) for a leaf past the reads of the declared type it names;
//! the tag, one unification of the indices for each pair of
//! constructors.

use luminus_terms::{Class, Declaration, Kind};

use super::{Answered, Next, Shape, Walk};
use crate::evaluate::Reader;
use crate::unify::{Equation, Unifying};
use crate::values::{Global, Instance, Node, Value};
use crate::waiting::Wanted;
use crate::world::{Context, Wrong};
use luminus_rules::Value as _;
use luminus_rules::{FrozenArray, InRun, waits};

/// One answer of a class.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(crate) enum Answer {
    No,
    /// Not known: yes in a generic body, either at an instance.
    Maybe,
    Yes,
}

impl Answer {
    fn of_bits(bits: u64) -> Answer {
        match bits & 0b11 {
            0 => Answer::No,
            1 => Answer::Maybe,
            _ => Answer::Yes,
        }
    }
}

/// The class of a type.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct TypeClass {
    pub(crate) in_program: Answer,
    pub(crate) used_once: Answer,
    /// Whether the type is known to be a proposition.
    pub(crate) proposition: bool,
}

impl TypeClass {
    pub(crate) const FREE: TypeClass = TypeClass::of(Answer::Yes, Answer::No);
    pub(crate) const LINEAR: TypeClass = TypeClass::of(Answer::Yes, Answer::Yes);
    pub(crate) const TRACKED: TypeClass = TypeClass::of(Answer::No, Answer::Yes);
    pub(crate) const GHOST: TypeClass = TypeClass::of(Answer::No, Answer::No);
    pub(crate) const PROPOSITIONS: TypeClass = TypeClass {
        proposition: true,
        ..TypeClass::GHOST
    };
    const UNKNOWN: TypeClass = TypeClass::of(Answer::Maybe, Answer::Maybe);

    const fn of(in_program: Answer, used_once: Answer) -> TypeClass {
        TypeClass {
            in_program,
            used_once,
            proposition: false,
        }
    }

    /// Whether a binder or a result of the type makes its function one
    /// that takes or gives a value used once (rule 6 of Rules): used once,
    /// or, out of the program, counted as `tracked` in a generic body.
    pub(crate) fn known_used_once(self) -> bool {
        self.used_once == Answer::Yes
            || (self.in_program == Answer::No && self.used_once == Answer::Maybe)
    }

    pub(crate) fn word(self) -> u64 {
        self.in_program as u64 | (self.used_once as u64) << 2 | u64::from(self.proposition) << 4
    }

    pub(crate) fn of_word(word: u64) -> TypeClass {
        TypeClass {
            in_program: Answer::of_bits(word),
            used_once: Answer::of_bits(word >> 2),
            proposition: word >> 4 & 1 == 1,
        }
    }

    /// Whether both answers are known, whatever the type variables stand
    /// for.
    pub(crate) fn known(self) -> bool {
        self.in_program != Answer::Maybe && self.used_once != Answer::Maybe
    }

    /// The class a declaration states in the place of `Type`.
    pub(crate) fn stated(class: Class) -> TypeClass {
        match class {
            Class::Free => TypeClass::FREE,
            Class::Linear => TypeClass::LINEAR,
            Class::Tracked => TypeClass::TRACKED,
            Class::Ghost => TypeClass::GHOST,
            Class::Proposition => TypeClass::PROPOSITIONS,
        }
    }

    /// What is known of a type that waits, from the sort it belongs to.
    fn selected(sort: Option<Class>) -> TypeClass {
        match sort {
            None => TypeClass::UNKNOWN,
            Some(Class::Linear) => TypeClass::of(Answer::Yes, Answer::Maybe),
            Some(Class::Tracked) => TypeClass::of(Answer::No, Answer::Maybe),
            Some(class) => TypeClass::stated(class),
        }
    }

    /// The class, with what a sort it belongs to selects where that is
    /// known.
    pub(crate) fn sorted(self, sort: Option<Class>) -> TypeClass {
        let selected = TypeClass::selected(sort);
        let known = |selected, own| match selected {
            Answer::Maybe => own,
            selected => selected,
        };
        TypeClass {
            in_program: known(selected.in_program, self.in_program),
            used_once: known(selected.used_once, self.used_once),
            proposition: self.proposition || selected.proposition,
        }
    }

    /// The class of a whole of two parts.
    pub(crate) fn join(self, other: TypeClass) -> TypeClass {
        TypeClass {
            in_program: self.in_program.max(other.in_program),
            used_once: self.used_once.max(other.used_once),
            proposition: self.proposition && other.proposition,
        }
    }

    /// What two branches share.
    pub(crate) fn shared(self, other: TypeClass) -> TypeClass {
        let share = |left, right| if left == right { left } else { Answer::Maybe };
        TypeClass {
            in_program: share(self.in_program, other.in_program),
            used_once: share(self.used_once, other.used_once),
            proposition: self.proposition && other.proposition,
        }
    }

    /// The class a field adds to its whole, under the mark of its binder.
    /// A mark changes how a proof is held, not that it is one.
    pub(crate) fn marked(self, mark: Option<Class>) -> TypeClass {
        let class = match mark {
            None | Some(Class::Free | Class::Proposition) => self,
            Some(Class::Ghost) => TypeClass::GHOST,
            Some(Class::Tracked) => TypeClass::of(Answer::No, self.used_once),
            Some(Class::Linear) => TypeClass::of(self.in_program, Answer::Yes),
        };
        TypeClass {
            proposition: self.proposition,
            ..class
        }
    }

    /// Whether the type belongs to a marked sort (`language/theory.md`,
    /// The class: a mark on `Type` selects types).
    pub(crate) fn belongs(self, sort: Class) -> bool {
        match sort {
            Class::Free => self.in_program == Answer::Yes && self.used_once == Answer::No,
            Class::Linear => self.in_program == Answer::Yes,
            Class::Tracked => self.in_program == Answer::No || self.proposition,
            Class::Ghost => {
                (self.in_program == Answer::No && self.used_once == Answer::No) || self.proposition
            }
            Class::Proposition => self.proposition,
        }
    }

    /// Whether a binder of the type may write the mark
    /// (`language/theory.md`, Where marks are written): `free` on a type
    /// known to be `free`, `linear` on one that may be in the program,
    /// `proposition` on a proposition. `tracked` on a type known to be
    /// `free` is a warning, and stands.
    pub(crate) fn takes(self, mark: Class) -> bool {
        match mark {
            Class::Free => self.in_program == Answer::Yes && self.used_once == Answer::No,
            Class::Linear => self.in_program != Answer::No,
            Class::Proposition => self.proposition,
            Class::Tracked | Class::Ghost => true,
        }
    }

    /// Whether a mark written inside a type changes how a value of the
    /// type is held at some instance: it holds the value otherwise than
    /// the class does, or the type cannot have it. `ghost Natural` and
    /// `free u64` change nothing; `ghost T` with `T: Type` does.
    pub(crate) fn changed_by(self, mark: Class) -> bool {
        let marked = self.marked(Some(mark));
        (marked.in_program, marked.used_once) != (self.in_program, self.used_once)
            || !self.takes(mark)
    }
}

impl Reader<'_, '_> {
    /// The class of `type_` read here, as its question answered.
    #[waits]
    pub(crate) fn class_answer(self, type_: Value) -> Result<TypeClass, Wrong> {
        let question = self
            .world
            .property(super::Property::Class, type_, self.context, self.clock);
        let answer = self.reply(Wanted::Property(question)).await?;
        Ok(TypeClass::of_word(Answered::of(answer).0))
    }

    /// The class of `type_` read at this reader's depth, as `class_answer`
    /// gives it; none also where the context does not reach the depth:
    /// the variables past it have no type known, and a question that
    /// reads one cannot be asked.
    #[waits]
    pub(crate) fn class_at_depth(self, type_: Value) -> Result<Option<TypeClass>, Wrong> {
        if self.world.depth(self.context) != self.depth {
            return Ok(None);
        }
        self.class_answer(type_).await.map(Some)
    }
}

impl TypeClass {
    /// Whether two marks of one binder hold a value of the type alike at
    /// every instance, each answer not known taken both ways, and the
    /// type can have both (`language/theory.md`, The class: a function
    /// type carries the marks of its binders). So `(b: free u64)` is
    /// `(b: u64)`, and `(x: linear T)` with `T: Type` is not `(x: T)`.
    pub(crate) fn alike(self, left: Option<Class>, right: Option<Class>) -> bool {
        if left == right {
            return true;
        }
        let takes = |mark: Option<Class>| mark.is_none_or(|mark| self.takes(mark));
        if !takes(left) || !takes(right) {
            return false;
        }
        let either = |answer| match answer {
            Answer::Maybe => [false, true],
            known => [known == Answer::Yes; 2],
        };
        either(self.in_program).into_iter().all(|in_program| {
            either(self.used_once)
                .into_iter()
                .all(|once| held(left, in_program, once) == held(right, in_program, once))
        })
    }
}

impl TypeClass {
    /// Whether two binders, of types of the classes given, hold their
    /// values apart by their marks (`language/theory.md`, The class):
    /// none where a class is not known whatever the type variables stand
    /// for, and two marks written alike are never apart.
    pub(crate) fn apart(
        (left, one): (Option<Class>, TypeClass),
        (right, other): (Option<Class>, TypeClass),
    ) -> Option<bool> {
        if left == right {
            return Some(false);
        }
        let holds = |mark, class: TypeClass| {
            held(
                mark,
                class.in_program == Answer::Yes,
                class.used_once == Answer::Yes,
            )
        };
        (one.known() && other.known()).then(|| holds(left, one) != holds(right, other))
    }
}

/// How a binder holds a value of a class under a mark: in the program,
/// and used once.
fn held(mark: Option<Class>, in_program: bool, once: bool) -> (bool, bool) {
    match mark {
        Some(Class::Ghost) => (false, false),
        Some(Class::Tracked) => (false, once),
        Some(Class::Linear) => (true, true),
        Some(Class::Free) => (true, false),
        None | Some(Class::Proposition) => (in_program, once),
    }
}

/// Whether two constructors of a `type` may meet (`Walk::needs_tag`),
/// read at `clock`: for the layout of a `type` of several constructors
/// (`layout.rs`).
#[waits]
pub(crate) fn needs_tag<'w, 'b>(
    reader: Reader<'w, 'b>,
    clock: crate::world::Clock,
    (former, instance): (Global, Instance),
) -> Result<bool, Wrong> {
    let world = reader.world;
    let asked = world.property(
        super::Property::Class,
        world.store.variable(0),
        Context::EMPTY,
        clock,
    );
    let walk = Walk::new(world, *world.properties.asked.get(asked.0)).in_run(reader.region);
    walk.constructors_meet(former, instance).await
}

/// The class of a function type of a kind: one that runs is a value of
/// the program held `free`; an erased or tracked one, and one the
/// checker runs, which has no code, is `ghost`.
pub(super) fn kind_class(kind: Kind) -> TypeClass {
    match kind {
        Kind::Runs => TypeClass::FREE,
        Kind::Erased | Kind::Tracked | Kind::Checked => TypeClass::GHOST,
    }
}

impl<'w> Walk<'w, '_> {
    /// The class of a type the walk reads without its parts.
    #[waits]
    pub(super) fn class_leaf(self, type_: Value, shape: Shape) -> Result<Next, Wrong> {
        let class = match shape {
            Shape::Sort => TypeClass::GHOST,
            Shape::Function { kind, closure } => {
                // A function type to a proposition is one: a `type` by
                // the class it states, so that no fields of a `type` that
                // may not be whole are read, and anything else by its
                // class.
                let mut values = FrozenArray::new();
                let mut context = self.asked.context;
                for _ in 0..self.reader.binders(closure) {
                    let binder = self.reader.binder_type(closure, values.read()).await?;
                    values = values.push(self, self.store().variable(self.world.depth(context)));
                    context = self.world.bind(context, binder, None);
                }
                let result = self.reader.result(closure, values.read()).await?;
                let result = self.reader.weak_head(result).await?.value();
                if let Node::Rigid { .. } = self.store().node_as_it_stands(result) {
                    TypeClass {
                        proposition: self.known_proposition(result, context).await?,
                        ..kind_class(kind)
                    }
                } else {
                    return Ok(Next::Ask(
                        vec![self.part(super::Property::Class, result, context)],
                        super::Then::Function(kind),
                    ));
                }
            }
            Shape::Declared {
                global,
                instance,
                arguments,
            } => {
                let list = self.store().list(arguments);
                if self.is_array(global)
                    && let [items, length] = list
                {
                    if let Node::Natural { magnitude, .. } = self
                        .store()
                        .node_as_it_stands(self.reader.weak_head(*length).await?.value())
                        && self.store().words(magnitude).is_empty()
                    {
                        return Ok(Next::Answer(TypeClass::FREE.word()));
                    }
                    return Ok(Next::Ask(
                        vec![self.part(super::Property::Class, *items, self.asked.context)],
                        super::Then::Same,
                    ));
                }
                self.stated_class(global, instance, arguments)
                    .await?
                    .map_or(TypeClass::UNKNOWN, TypeClass::stated)
            }
            Shape::Ahead {
                global,
                instance,
                arguments,
            } => self
                .stated_class(global, instance, arguments)
                .await?
                .map_or(TypeClass::UNKNOWN, TypeClass::stated),
            Shape::Waiting | Shape::Branches { .. } => {
                match self.waiting_sort(type_, self.asked.context).await? {
                    Some(sort) => TypeClass::selected(sort),
                    // Anything else not known counts as `linear`.
                    None => TypeClass::UNKNOWN,
                }
            }
            Shape::Tuple(_) | Shape::Former { .. } | Shape::Standing(_) => {
                return Err(Wrong::Malformed);
            }
        };
        Ok(Next::Answer(class.word()))
    }

    /// Whether a type is known to be a proposition, read at its head: a
    /// `type` or a declared former by the class it states alone, so that
    /// the class of a function type reads no fields of a `type` that may
    /// not be whole; a function type by its result, a tuple type by its
    /// fields.
    #[waits]
    pub(super) fn known_proposition(self, type_: Value, context: Context) -> Result<bool, Wrong> {
        let mut type_ = type_;
        let mut context = context;
        loop {
            let head = self.reader.weak_head(type_).await?;
            let node = self.store().node(head);
            // A declared member at its head, stated with its class.
            let declared = match node {
                Node::Waits {
                    head: crate::values::Head::Global(global, _),
                    ..
                } => matches!(
                    self.reader.declaration(global).await?,
                    Some((
                        Declaration::External { .. } | Declaration::Declared { .. },
                        _
                    ))
                ),
                _ => false,
            };
            match node {
                Node::Rigid {
                    global,
                    instance,
                    arguments,
                } => {
                    return Ok(self.stated_class(global, instance, arguments).await?
                        == Some(Class::Proposition));
                }
                Node::FunctionType { closure, .. } => {
                    let mut values = FrozenArray::new();
                    for _ in 0..self.reader.binders(closure) {
                        let binder = self.reader.binder_type(closure, values.read()).await?;
                        values =
                            values.push(self, self.store().variable(self.world.depth(context)));
                        context = self.world.bind(context, binder, None);
                    }
                    type_ = self.reader.result(closure, values.read()).await?;
                }
                // A tuple of propositions is one.
                Node::TupleType(closure) => {
                    let mut values = FrozenArray::new();
                    for _ in 0..self.reader.binders(closure) {
                        let field = self.reader.binder_type(closure, values.read()).await?;
                        if !self.known_proposition(field, context).await? {
                            return Ok(false);
                        }
                        values =
                            values.push(self, self.store().variable(self.world.depth(context)));
                        context = self.world.bind(context, field, None);
                    }
                    return Ok(true);
                }
                Node::Waits {
                    head: crate::values::Head::Global(global, instance),
                    ..
                } if declared
                    && let Some(arguments) = self
                        .reader
                        .applied(head.value())
                        .map(|(_, _, arguments)| self.store().values(&arguments)) =>
                {
                    return Ok(self.stated_class(global, instance, arguments).await?
                        == Some(Class::Proposition));
                }
                Node::Waits { .. } => {
                    return Ok(self.waiting_sort(head.value(), context).await?
                        == Some(Some(Class::Proposition)));
                }
                _ => return Ok(false),
            }
        }
    }

    /// Whether two constructors of a `type` may meet: their result types,
    /// over new variables for the parameters and for the fields of both,
    /// unify. Read where no variable is in scope.
    #[waits]
    pub(super) fn needs_tag(self, former: Global, instance: Instance) -> Result<bool, Wrong> {
        let walk = Walk::new(
            self.world,
            super::PropertyAsked {
                context: Context::EMPTY,
                ..self.asked
            },
        )
        .in_run(self.reader.region);
        walk.constructors_meet(former, instance).await
    }

    #[waits]
    fn constructors_meet(self, former: Global, instance: Instance) -> Result<bool, Wrong> {
        let constructors = self.freeze(&self.constructors(former));
        if constructors.len() < 2 {
            return Ok(false);
        }
        let Some((Declaration::Former { parameters, .. }, _)) =
            self.reader.declaration(former).await?
        else {
            return Err(Wrong::Malformed);
        };
        let declared = self.reader.declared_type(former, instance).await?;
        let closure = match self
            .store()
            .node_as_it_stands(self.reader.weak_head(declared).await?.value())
        {
            Node::FunctionType { closure, .. } => closure,
            _ => return Ok(true),
        };
        if self.reader.binders(closure) == parameters as usize {
            return Ok(true);
        }
        let mut context = Context::EMPTY;
        let mut variables = FrozenArray::new();
        for _ in 0..parameters {
            let binder = self.reader.binder_type(closure, variables.read()).await?;
            variables = variables.push(self, self.store().variable(self.world.depth(context)));
            context = self.world.bind(context, binder, None);
        }
        let variables = variables.read();
        let mut results = FrozenArray::new();
        for &constructor in constructors {
            let (_, inside) = self
                .constructed(constructor, instance, variables, context)
                .await?;
            let fields = self.world.depth(inside) - self.world.depth(context);
            context = inside;
            let result = self
                .constructor_result(constructor, instance, variables, (context, fields))
                .await?;
            results = results.push(self, result);
        }
        for first in 0..results.len() {
            for second in first + 1..results.len() {
                let equations = self
                    .index_equations(closure, (results[first], results[second]))
                    .await?;
                let unifying = Unifying::new(self.reader, context);
                if unifying.unify(equations).await?.is_some() {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    /// The result type of a constructor at `parameters`, its fields the
    /// last `fields` variables of `context`.
    #[waits]
    fn constructor_result(
        self,
        constructor: Global,
        instance: Instance,
        parameters: &'w [Value],
        (context, fields): (Context, u32),
    ) -> Result<Value, Wrong> {
        let Some(closure) = self.constructor_closure(constructor, instance).await? else {
            return self.reader.declared_type(constructor, instance).await;
        };
        let depth = self.world.depth(context);
        let values = self.freeze_each(
            parameters
                .iter()
                .copied()
                .chain((0..fields).map(|at| self.store().variable(depth - fields + at))),
        );
        self.reader.result(closure, values).await
    }

    /// The equations of the arguments of two applications of a `type`,
    /// each at the type its binder has under the arguments before it:
    /// frozen, as the caller unifies them across its waits.
    #[waits]
    fn index_equations(
        self,
        closure: crate::values::Closure,
        (left, right): (Value, Value),
    ) -> Result<&'w [Equation], Wrong> {
        let left = match self
            .store()
            .node_as_it_stands(self.reader.weak_head(left).await?.value())
        {
            Node::Rigid { arguments, .. } => self.store().list(arguments),
            _ => return Err(Wrong::Malformed),
        };
        let right = match self
            .store()
            .node_as_it_stands(self.reader.weak_head(right).await?.value())
        {
            Node::Rigid { arguments, .. } => self.store().list(arguments),
            _ => return Err(Wrong::Malformed),
        };
        let mut equations = FrozenArray::new();
        for position in 0..left.len().min(right.len()) {
            let left_type = self.reader.binder_type(closure, &left[..position]).await?;
            let right_type = self.reader.binder_type(closure, &right[..position]).await?;
            equations = equations.push(
                self,
                Equation {
                    left: left[position],
                    right: right[position],
                    left_type,
                    right_type,
                },
            );
        }
        Ok(equations.read())
    }
}

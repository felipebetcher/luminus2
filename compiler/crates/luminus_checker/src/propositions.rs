//! What is known of a value with no type inferred (`language/theory.md`,
//! Conversion and equality, Propositions): the type of a value that
//! waits, read off its head and what is done to it; whether a type is a
//! proposition; and whether a value is a proof, which conversion reads
//! so that two proofs of one proposition convert.
//!
//! A variable has the type its context gives it; a variable bound past
//! the context has none known. Whoever goes under binders binds each
//! with its type (`bound`), and under the fields of a branch with their
//! types at the parameters of the type taken apart, where that type is
//! found (`under_fields`). A member has its declared type, a `cast` the
//! type it is cast to. A call has the result of the type of what it
//! calls, a field the type of its binder at the fields before it, a
//! `match` its motive at its scrutinee. A statement that takes a value
//! apart has no type known here.
//!
//! A proof is known as such where it is a proof the checker is not
//! shown, an `ap`, what a member stated to give a proof gives, or a
//! value that waits whose type is a proposition, through calls and
//! fields only: a `match` on a proof may give data.
//!
//! Time: O(the eliminations of the value), each the cost of a weak head
//! and of reading a binder; a variable's type O(its distance in the
//! context); the fields of a branch, the type of what it takes apart and
//! a binder read for each field.

use luminus_terms::{Class, Declaration, Judgment, Read};

use crate::evaluate::Reader;
use crate::values::{Elimination, Environment, Global, Head, Instance, Node, Spine, Value};
use crate::waiting::step;
use crate::world::Wrong;
use luminus_rules::{Values, waits};

impl Reader<'_, '_> {
    /// The type of the variable at `level`, where the context gives it.
    pub(crate) fn variable_type(self, level: u32) -> Option<Value> {
        let depth = self.world.depth(self.context);
        let index = depth.checked_sub(level + 1)?;
        self.world.type_of(self.context, index)
    }

    /// The declared type of a member, read under `instance`.
    #[waits]
    pub(crate) fn declared_type(self, global: Global, instance: Instance) -> Result<Value, Wrong> {
        let declaration = self.declaration(global).ok_or(Wrong::Undeclared)?;
        self.evaluate(
            global.source,
            instance,
            Environment::EMPTY,
            declaration.type_(),
        )
        .await
    }

    /// The type of a value, where it is known with no type inferred: a
    /// value that waits, a member applied, a proof.
    #[waits]
    pub(crate) fn type_of(self, value: Value) -> Result<Option<Value>, Wrong> {
        let store = self.store();
        let (head, spine) = match store.node(value) {
            Node::Waits { head, spine } => (head, spine),
            Node::Proof { proposition } => return Ok(Some(proposition)),
            Node::Rigid {
                global,
                instance,
                arguments,
            } => {
                let declared = self.declared_type(global, instance).await?;
                let arguments = Values::of(run, store.list(arguments));
                return self.applied_type(declared, arguments).await;
            }
            _ => return Ok(None),
        };
        let reader = self;
        let mut type_ = match head {
            Head::Variable(level) => match self.variable_type(level) {
                Some(type_) => type_,
                None => return Ok(None),
            },
            Head::Global(global, instance) => self.declared_type(global, instance).await?,
            Head::Cast(cast) => cast.to,
            Head::Join(_) => return Ok(None),
            Head::Repeated(closure) => {
                reader
                    .plain(move |work| reader.repeated_type(work, closure))
                    .await?
            }
            Head::Moved(closure) => {
                reader
                    .plain(move |work| reader.moved_type(work, closure))
                    .await?
            }
        };
        let mut at = store.value(Node::Waits {
            head,
            spine: Spine::NONE,
        });
        let eliminations = Values::of(run, &store.eliminations(spine));
        for elimination in eliminations {
            step(run)?;
            type_ = match elimination {
                Elimination::Apply(arguments) => {
                    let arguments = Values::of(run, store.list(arguments));
                    match self.applied_type(type_, arguments).await? {
                        Some(type_) => type_,
                        None => return Ok(None),
                    }
                }
                Elimination::Project(field) => match self.field_type(type_, at, field).await? {
                    Some(type_) => type_,
                    None => return Ok(None),
                },
                Elimination::Field { type_: stated, .. } => stated,
                Elimination::Match(closure) => {
                    let block = self.world.source(closure.source);
                    let luminus_terms::Form::Match { motive, .. } = block.form(closure.term) else {
                        return Err(Wrong::Malformed);
                    };
                    let environment = store.push(closure.environment, at);
                    self.evaluate(
                        closure.source,
                        closure.instance,
                        environment,
                        block.branch_form(motive).body,
                    )
                    .await?
                }
                Elimination::Take(_) => return Ok(None),
            };
            at = self.eliminate(at, Values::of(run, &[elimination])).await?;
        }
        Ok(Some(type_))
    }

    /// The type of a call of a value of `type_` given `arguments`.
    #[waits]
    fn applied_type(self, type_: Value, arguments: Values<Value>) -> Result<Option<Value>, Wrong> {
        if arguments.is_empty() {
            return Ok(Some(type_));
        }
        let reader = self;
        let type_ = reader.read_type(type_).await?;
        match self.store().node(type_) {
            Node::FunctionType { closure, .. } if self.binders(closure) == arguments.len() => {
                self.result(closure, arguments).await.map(Some)
            }
            _ => Ok(None),
        }
    }

    /// The type of the field `field` of `whole`, a value of `type_`: a
    /// tuple's, or a record's at the parameters of its type.
    #[waits]
    fn field_type(self, type_: Value, whole: Value, field: u32) -> Result<Option<Value>, Wrong> {
        let store = self.store();
        let reader = self;
        let type_ = reader.read_type(type_).await?;
        let before = Values::new(run);
        let closure = match store.node(type_) {
            Node::TupleType(closure) => closure,
            Node::Rigid {
                global,
                instance,
                arguments,
            } => {
                let Some(Declaration::Former { parameters, .. }) = self.declaration(global) else {
                    return Ok(None);
                };
                let block = self.world.source(global.source);
                let [constructor] = *block.constructors(global.member) else {
                    return Ok(None);
                };
                let constructor = Global {
                    source: global.source,
                    member: constructor,
                };
                let declared = self.declared_type(constructor, instance).await?;
                let Node::FunctionType { closure, .. } = store.node(declared) else {
                    return Ok(None);
                };
                let arguments = store.list(arguments);
                let Some(parameters) = arguments.get(..parameters as usize) else {
                    return Ok(None);
                };
                for parameter in parameters {
                    before.push(run, *parameter);
                }
                closure
            }
            _ => return Ok(None),
        };
        if before.len() + field as usize >= self.binders(closure) {
            return Ok(None);
        }
        for index in 0..field {
            before.push(run, self.project(whole, index).await?);
        }
        self.binder_type(closure, before).await.map(Some)
    }

    /// Whether a type is known to be a proposition: a function type to
    /// one, a tuple type of them, and any type whose sort is `proposition
    /// Type`.
    #[waits]
    pub(crate) fn is_proposition(self, type_: Value) -> Result<bool, Wrong> {
        step(run)?;
        let store = self.store();
        // A call that waits has the sort its head's declared type ends in,
        // as it does at each step it is opened.
        let mut type_ = type_;
        while let Node::Waits { .. } = store.node(type_) {
            if self.sort_is_proposition(type_).await? {
                return Ok(true);
            }
            match self.open(type_).await? {
                Some(opened) => type_ = opened,
                None => return Ok(false),
            }
        }
        match store.node(type_) {
            Node::Sort { .. } | Node::Function { .. } | Node::Tuple(_) => Ok(false),
            Node::FunctionType { closure, .. } => {
                let variables = Values::new(run);
                let inside = self.under_each_binder(closure, variables).await?;
                let result = inside.result(closure, variables).await?;
                inside.is_proposition(result).await
            }
            // A tuple type of no field has one value, as a proposition
            // does.
            Node::TupleType(closure) => {
                let count = self.binders(closure);
                let mut reader = self;
                let variables = Values::new(run);
                for _ in 0..count {
                    let field = reader.binder_type(closure, variables).await?;
                    if !reader.is_proposition(field).await? {
                        return Ok(false);
                    }
                    let (inner, variable) = reader.bound(field);
                    reader = inner;
                    variables.push(run, variable);
                }
                Ok(true)
            }
            _ => self.sort_is_proposition(type_).await,
        }
    }

    /// Whether the type of `type_`, where it is known, is `proposition
    /// Type`.
    #[waits]
    fn sort_is_proposition(self, type_: Value) -> Result<bool, Wrong> {
        let Some(sort) = self.type_of(type_).await? else {
            return Ok(false);
        };
        let sort = self.weak_head(sort).await?;
        Ok(matches!(
            self.store().node(sort),
            Node::Sort {
                class: Some(Class::Proposition),
                ..
            }
        ))
    }

    /// This reader with one more variable, of `type_`, and the variable.
    pub(crate) fn bound(self, type_: Value) -> (Self, Value) {
        let depth = self.depth;
        let variable = self.store().variable(depth);
        let context = if self.world.depth(self.context) == depth {
            self.world.bind(self.context, type_, None)
        } else {
            self.context
        };
        (
            Reader {
                context,
                depth: depth + 1,
                ..self
            },
            variable,
        )
    }

    /// This reader under the binders of `closure`, a function type, a
    /// function or a tuple type, a variable for each pushed to
    /// `variables`.
    #[waits]
    pub(crate) fn under_each_binder(
        self,
        closure: crate::values::Closure,
        variables: Values<Value>,
    ) -> Result<Self, Wrong> {
        let count = self.binders(closure);
        let mut reader = self;
        for _ in 0..count {
            let type_ = reader.binder_type(closure, variables).await?;
            let (inner, variable) = reader.bound(type_);
            reader = inner;
            variables.push(run, variable);
        }
        Ok(reader)
    }

    /// This reader under the binders of `closure`, a function type, a
    /// function or a tuple type, and a variable for each.
    #[waits]
    pub(crate) fn under_binders(
        self,
        closure: crate::values::Closure,
    ) -> Result<(Self, Vec<Value>), Wrong> {
        let variables = Values::new(run);
        let reader = self.under_each_binder(closure, variables).await?;
        Ok((reader, variables.read(&run).to_vec()))
    }

    /// This reader under the fields of the constructor `number` of the
    /// `type` that `taken` is of, as a branch that takes it apart binds
    /// them, and a variable for each. Where the context is in step with
    /// the depth and the type of `taken` is found, each field is bound
    /// with its type at the type's parameters; elsewhere the variables
    /// are past the context, which no longer reaches the depth.
    #[waits]
    pub(crate) fn under_fields(
        self,
        taken: Value,
        number: Option<u32>,
        fields: usize,
    ) -> Result<(Self, Vec<Value>), Wrong> {
        let store = self.store();
        let variables = Values::new(run);
        for index in 0..fields as u32 {
            variables.push(run, store.variable(self.depth + index));
        }
        let past = Reader {
            depth: self.depth + fields as u32,
            ..self
        };
        let types = Values::new(run);
        let found = match number {
            Some(number) if fields > 0 && self.world.depth(self.context) == self.depth => {
                self.field_types(taken, number, variables, types).await?
            }
            _ => false,
        };
        if !found {
            return Ok((past, variables.read(&run).to_vec()));
        }
        let mut reader = self;
        for type_ in types.read(&run) {
            reader = reader.bound(*type_).0;
        }
        Ok((reader, variables.read(&run).to_vec()))
    }

    /// The types of the fields of the constructor `number` of the `type`
    /// that `taken` is of, at its parameters and over `variables` for
    /// the fields, pushed to `types`: false where the type is not found.
    #[waits]
    fn field_types(
        self,
        taken: Value,
        number: u32,
        variables: Values<Value>,
        types: Values<Value>,
    ) -> Result<bool, Wrong> {
        let Some(type_) = self.type_of(taken).await? else {
            return Ok(false);
        };
        let type_ = self.weak_head(type_).await?;
        let Some((constructor, instance, values)) =
            self.rigid_parts(type_)
                .and_then(|(former, instance, arguments)| {
                    let Some(Declaration::Former { parameters, .. }) = self.declaration(former)
                    else {
                        return None;
                    };
                    let block = self.world.source(former.source);
                    let (Some(member), Some(parameters)) = (
                        block.constructors(former.member).get(number as usize),
                        arguments.get(..parameters as usize),
                    ) else {
                        return None;
                    };
                    let constructor = Global {
                        source: former.source,
                        member: *member,
                    };
                    Some((constructor, instance, Values::of(run, parameters)))
                })
        else {
            return Ok(false);
        };
        let declared = self.declared_type(constructor, instance).await?;
        let declared = self.weak_head(declared).await?;
        let Node::FunctionType { closure, .. } = self.store().node(declared) else {
            return Ok(false);
        };
        if self.binders(closure) != values.len() + variables.len() {
            return Ok(false);
        }
        for variable in variables {
            types.push(run, self.binder_type(closure, values).await?);
            values.push(run, variable);
        }
        Ok(true)
    }

    /// Whether a value is known to be a proof, with no type inferred.
    #[waits]
    pub(crate) fn is_proof(self, value: Value) -> Result<bool, Wrong> {
        let store = self.store();
        match store.node(value) {
            Node::Proof { .. } | Node::Ap { .. } => Ok(true),
            Node::Rigid { global, .. } => Ok(self.gives_proof(global)),
            Node::Waits { head, spine } => {
                let plain = store.eliminations(spine).iter().all(|elimination| {
                    matches!(elimination, Elimination::Apply(_) | Elimination::Project(_))
                });
                if !plain {
                    return Ok(false);
                }
                if let Head::Global(global, _) = head
                    && self.gives_proof(global)
                {
                    return Ok(true);
                }
                match self.type_of(value).await? {
                    Some(type_) => self.is_proposition(type_).await,
                    None => Ok(false),
                }
            }
            _ => Ok(false),
        }
    }

    /// What a type ends in past the binders of every function type it
    /// is, at its weak head, and the reader under those binders.
    #[waits]
    pub(crate) fn ends_in(self, type_: Value) -> Result<(Self, Value), Wrong> {
        let mut reader = self;
        let mut type_ = reader.weak_head(type_).await?;
        while let Node::FunctionType { closure, .. } = reader.store().node(type_) {
            step(run)?;
            let variables = Values::new(run);
            reader = reader.under_each_binder(closure, variables).await?;
            let result = reader.result(closure, variables).await?;
            type_ = reader.weak_head(result).await?;
        }
        Ok((reader, type_))
    }

    /// Whether a member is stated to give a proof at any arguments.
    pub(crate) fn gives_proof(self, global: Global) -> bool {
        self.world.source(global.source).gives_proof(global.member)
    }
}

/// The judgment a goal is at its one argument, at its head or opened to
/// it a step at a time: a call of a definition stated a judgment
/// (`NoSize`, `Plain`) is its goal before it unfolds to what it states.
#[waits]
pub(crate) fn judgment_goal<'w, 'b>(
    reader: Reader<'w, 'b>,
    goal: Value,
) -> Result<Option<(Judgment, Value)>, Wrong> {
    let mut value = goal;
    loop {
        if let Some((global, _, arguments)) = reader.applied(value)
            && let [argument] = arguments[..]
            && let Some(judgment) = reader.known(global).and_then(Judgment::of)
        {
            return Ok(Some((judgment, argument)));
        }
        match reader.open(value).await? {
            Some(next) => value = next,
            None => return Ok(None),
        }
    }
}

/// Whether an argument of what may not end stands at an erased binder,
/// of `type_` written with `mark`: one marked `ghost`, or whose type is a
/// proposition or a sort.
#[waits]
pub(crate) fn erased_binder<'w, 'b>(
    reader: Reader<'w, 'b>,
    mark: Option<Class>,
    type_: Value,
) -> Result<bool, Wrong> {
    if matches!(mark, Some(Class::Ghost | Class::Proposition)) {
        return Ok(true);
    }
    let head = reader.weak_head(type_).await?;
    if matches!(reader.world.store.node(head), Node::Sort { .. }) {
        return Ok(true);
    }
    reader.is_proposition(type_).await
}

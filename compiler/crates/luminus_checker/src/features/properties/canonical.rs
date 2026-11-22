//! The key a `type` at its arguments is asked at (`mod.rs`): what its
//! answer reads, and no more.
//!
//! - An argument that is a type stands as a new variable of the answer
//!   the property gave it (`Stand`): no rule takes a type apart, so a
//!   field reads a type it is given through the same property alone.
//!   Where the class of a type is not known, the answer says less than
//!   the type, and the type stays.
//! - The variables the other arguments and the facts mention are renamed
//!   in the order of their levels, and their types are the context of
//!   the key; a variable their types mention, and no argument, stands as
//!   a variable of no known type. So a variable the walk made for a field
//!   is renamed as the one made before at that field was, and the chain
//!   of the fields made before it is no part of the key.
//!
//! A closure keeps of its environment what its term can see, so two
//! closures that read the same values are one.
//!
//! Time: one visit of each part of the arguments, the facts and the
//! types of the variables they mention. Space: the values renamed.

use luminus_terms::{Declaration, Form, Read, Target, Term};

use super::class::TypeClass;
use luminus_rules::{Owned, Run, Values, waits};

use super::{Asking, Next, Property, PropertyAsked, Stand, Then, Walk};
use crate::values::{
    Cast, Closure, Elimination, Environment, Family, Global, Head, Node, Source, Spine,
    StatementClosure, Value, Values as ValueList,
};
use crate::waiting::step;
use crate::world::{Context, Wrong};

/// The variables a term reads of the scope around it, by their index
/// from the innermost, in order.
fn free_indices(
    run: Run<'_, '_>,
    block: &luminus_terms::Block,
    term: Term,
) -> Result<Vec<u32>, Wrong> {
    let mut read = Vec::new();
    let mut stack = vec![(term, 0)];
    while let Some((term, under)) = stack.pop() {
        step(run)?;
        let form = block.form(term);
        if let Form::Variable(index) = form
            && index >= under
        {
            read.push(index - under);
        }
        form.parts(|branch| block.branch_form(branch), &mut |part, inside| {
            stack.push((part, under + inside));
        });
    }
    read.sort_unstable();
    read.dedup();
    Ok(read)
}

/// What a visit of a value does at what it meets, and what it found: the
/// run owns it while the visit waits (`Owned`).
#[derive(Clone)]
pub(super) enum Visitor {
    /// The variables met, their levels kept.
    Collected(Vec<u32>),
    /// Each variable renamed as the pairs, old level to new, say.
    Renamed(Vec<(u32, u32)>),
    /// Each variable read at the level the pairs renamed it from.
    Back(Vec<(u32, u32)>),
    /// Whether a variable at or above `level` is met.
    Above { level: u32, found: bool },
    /// Whether `member` is met.
    Names { member: Global, found: bool },
    /// Whether a `type` being declared is met, or a variable that
    /// stands for a type that holds one.
    Declared { found: bool },
}

impl Visitor {
    /// Whether the visit found what it looks for.
    pub(super) fn found(&self) -> bool {
        match self {
            Visitor::Above { found, .. }
            | Visitor::Names { found, .. }
            | Visitor::Declared { found } => *found,
            Visitor::Collected(_) | Visitor::Renamed(_) | Visitor::Back(_) => false,
        }
    }

    /// The level a variable is read at.
    fn variable(&mut self, walk: &Walk<'_, '_>, level: u32) -> Result<u32, Wrong> {
        match self {
            Visitor::Collected(levels) => {
                if !levels.contains(&level) {
                    levels.push(level);
                }
                Ok(level)
            }
            Visitor::Renamed(renaming) => renaming
                .iter()
                .find(|(old, _)| *old == level)
                .map(|(_, new)| *new)
                .ok_or(Wrong::Malformed),
            Visitor::Back(renaming) => renaming
                .iter()
                .find(|(_, new)| *new == level)
                .map(|(old, _)| *old)
                .ok_or(Wrong::Malformed),
            Visitor::Above {
                level: above,
                found,
            } => {
                *found |= level >= *above;
                Ok(level)
            }
            Visitor::Names { .. } => Ok(level),
            Visitor::Declared { found } => {
                let stands = walk.world.stands(walk.asked.standing);
                if stands
                    .iter()
                    .any(|stand| stand.level == level && stand.answer == 1)
                {
                    *found = true;
                }
                Ok(level)
            }
        }
    }

    /// A member a value names.
    fn global(&mut self, walk: &Walk<'_, '_>, global: Global) {
        match self {
            Visitor::Names { member, found } => *found |= global == *member,
            Visitor::Declared { found } => *found |= walk.names_declared(global),
            _ => {}
        }
    }

    /// The term of a closure, read under the values the visit gives it:
    /// a term of the block in work names a `type` being declared where it
    /// mentions it.
    fn term(&mut self, walk: &Walk<'_, '_>, source: Source, term: Term) {
        let Visitor::Declared { found } = self else {
            return;
        };
        if source != Source::Work || *found {
            return;
        }
        let block = walk.world.block;
        let mut stack = vec![term];
        while let Some(term) = stack.pop() {
            let form = block.form(term);
            if let Form::Mention(Target::Own(member), _) = form
                && walk.names_declared(Global {
                    source: Source::Work,
                    member,
                })
            {
                *found = true;
                return;
            }
            form.parts(|branch| block.branch_form(branch), &mut |part, _| {
                stack.push(part)
            });
        }
    }
}

/// A key a `type` is asked at.
struct Key {
    /// The values it reads, renamed.
    renamed: Vec<Value>,
    /// The variables that stand for a type by its answer.
    standing: Vec<Value>,
    /// What the key is asked with.
    asked: PropertyAsked,
    /// Each level renamed, with its level in the key.
    renaming: Vec<(u32, u32)>,
}

impl<'w, 'b> Walk<'w, 'b> {
    /// `value` with each variable read at the level `visitor` gives it,
    /// each closure keeping of its environment what its term sees.
    #[waits]
    pub(super) fn visit(self, value: Value, visitor: Owned<Visitor>) -> Result<Value, Wrong> {
        step(run)?;
        let store = self.store();
        let node = match store.node(value) {
            Node::Sort { .. } | Node::Natural { .. } => return Ok(value),
            Node::FunctionType { kind, closure } => Node::FunctionType {
                kind,
                closure: self.visit_closure(closure, 0, visitor).await?,
            },
            Node::Function { kind, closure } => Node::Function {
                kind,
                closure: self.visit_closure(closure, 0, visitor).await?,
            },
            Node::TupleType(closure) => {
                Node::TupleType(self.visit_closure(closure, 0, visitor).await?)
            }
            Node::Tuple(fields) => Node::Tuple(self.visit_values(fields, visitor).await?),
            Node::Rigid {
                global,
                instance,
                arguments,
            } => {
                visitor.with(run, |visitor| visitor.global(&self, global));
                Node::Rigid {
                    global,
                    instance,
                    arguments: self.visit_values(arguments, visitor).await?,
                }
            }
            Node::Proof { proposition } => Node::Proof {
                proposition: self.visit(proposition, visitor).await?,
            },
            Node::Offset { natural, by, rest } => Node::Offset {
                natural,
                by,
                rest: self.visit(rest, visitor).await?,
            },
            Node::Allocated { call, part } => Node::Allocated {
                call: self.visit(call, visitor).await?,
                part,
            },
            Node::Word {
                type_,
                negative,
                magnitude,
            } => Node::Word {
                type_: self.visit(type_, visitor).await?,
                negative,
                magnitude,
            },
            Node::Ap {
                family,
                left,
                right,
            } => Node::Ap {
                family: self.visit(family, visitor).await?,
                left: self.visit(left, visitor).await?,
                right: self.visit(right, visitor).await?,
            },
            Node::Family(id) => {
                let family = match store.family_of(id) {
                    Family::Binder {
                        closure,
                        given,
                        index,
                    } => Family::Binder {
                        closure: self.visit_closure(closure, 0, visitor).await?,
                        given: self.visit_values(given, visitor).await?,
                        index,
                    },
                    Family::Pointwise {
                        equal,
                        closure,
                        left,
                        right,
                    } => {
                        visitor.with(run, |visitor| visitor.global(&self, equal.0));
                        Family::Pointwise {
                            equal,
                            closure: self.visit_closure(closure, 0, visitor).await?,
                            left: self.visit(left, visitor).await?,
                            right: self.visit(right, visitor).await?,
                        }
                    }
                    Family::Part {
                        equal,
                        sort,
                        left,
                        right,
                        index,
                    } => {
                        visitor.with(run, |visitor| visitor.global(&self, equal.0));
                        Family::Part {
                            equal,
                            sort: self.visit(sort, visitor).await?,
                            left: (
                                self.visit_closure(left.0, 0, visitor).await?,
                                self.visit_values(left.1, visitor).await?,
                            ),
                            right: (
                                self.visit_closure(right.0, 0, visitor).await?,
                                self.visit_values(right.1, visitor).await?,
                            ),
                            index,
                        }
                    }
                };
                return Ok(store.family(family));
            }
            Node::Waits { head, spine } => {
                let head = match head {
                    Head::Variable(level) => {
                        Head::Variable(visitor.with(run, |visitor| visitor.variable(&self, level))?)
                    }
                    Head::Global(global, instance) => {
                        visitor.with(run, |visitor| visitor.global(&self, global));
                        Head::Global(global, instance)
                    }
                    Head::Join(statement) => {
                        Head::Join(self.visit_statement(statement, visitor).await?)
                    }
                    Head::Cast(cast) => Head::Cast(Cast {
                        from: self.visit(cast.from, visitor).await?,
                        to: self.visit(cast.to, visitor).await?,
                        value: self.visit(cast.value, visitor).await?,
                    }),
                    Head::Moved(closure) => {
                        Head::Moved(self.visit_closure(closure, 0, visitor).await?)
                    }
                    Head::Repeated(closure) => {
                        Head::Repeated(self.visit_closure(closure, 0, visitor).await?)
                    }
                };
                let eliminations = Values::of(run, &store.eliminations(spine));
                let mut rebuilt = Spine::NONE;
                for at in 0..eliminations.len(run) {
                    let elimination = match eliminations.get(run, at) {
                        Elimination::Apply(arguments) => {
                            Elimination::Apply(self.visit_values(arguments, visitor).await?)
                        }
                        Elimination::Project(field) => Elimination::Project(field),
                        Elimination::Match(closure) => {
                            Elimination::Match(self.visit_closure(closure, 0, visitor).await?)
                        }
                        Elimination::Take(statement) => {
                            Elimination::Take(self.visit_statement(statement, visitor).await?)
                        }
                        Elimination::Field { type_, field } => Elimination::Field {
                            type_: self.visit(type_, visitor).await?,
                            field,
                        },
                    };
                    rebuilt = store.extend(rebuilt, elimination);
                }
                Node::Waits {
                    head,
                    spine: rebuilt,
                }
            }
        };
        Ok(store.value(node))
    }

    #[waits]
    fn visit_values(self, values: ValueList, visitor: Owned<Visitor>) -> Result<ValueList, Wrong> {
        let list = self.store().list(values);
        let visited = Values::new(run);
        for at in 0..list.len() {
            let value = self.visit(list[at], visitor).await?;
            visited.push(run, value);
        }
        Ok(self.store().values(visited.read(&run)))
    }

    /// A closure, keeping of its environment the values its term reads,
    /// and the first `more` beyond its free range: each value it does
    /// not read is the lowest sort, which stands for nothing.
    #[waits]
    fn visit_closure(
        self,
        closure: Closure,
        more: u32,
        visitor: Owned<Visitor>,
    ) -> Result<Closure, Wrong> {
        let store = self.store();
        visitor.with(run, |visitor| {
            visitor.term(&self, closure.source, closure.term)
        });
        let block = self.world.source(closure.source);
        let range = block.free_range(closure.term) + more;
        let read = if more == 0 {
            Values::of(run, &free_indices(run, block, closure.term)?)
        } else {
            Values::of(run, &(0..range).collect::<Vec<u32>>())
        };
        let unread = store.value(Node::Sort {
            class: None,
            level: store.lowest(),
        });
        let values = Values::new(run);
        for back in 0..range {
            let index = range - 1 - back;
            if read.read(&run).binary_search(&index).is_err() {
                values.push(run, unread);
                continue;
            }
            let value = store
                .lookup(closure.environment, index)
                .ok_or(Wrong::Malformed)?;
            let value = self.visit(value, visitor).await?;
            values.push(run, value);
        }
        let environment = values
            .read(&run)
            .iter()
            .fold(Environment::EMPTY, |environment, value| {
                store.push(environment, *value)
            });
        Ok(Closure {
            environment,
            ..closure
        })
    }

    #[waits]
    fn visit_statement(
        self,
        statement: crate::values::Statement,
        visitor: Owned<Visitor>,
    ) -> Result<crate::values::Statement, Wrong> {
        let store = self.store();
        let read = store.statement_closure(statement);
        let closure = self
            .visit_closure(read.closure, read.before, visitor)
            .await?;
        Ok(store.statement(StatementClosure { closure, ..read }))
    }

    /// A `type` at its arguments asked at its key, the answers of its
    /// arguments that are types given.
    #[waits]
    pub(super) fn former_key<'a>(
        self,
        node: Value,
        types: &'a [(usize, Option<u64>)],
        answers: &'a [u64],
    ) -> Result<Next, Wrong> {
        let property = self.asked.property;
        let store = self.store();
        let Node::Rigid {
            global,
            instance,
            arguments,
        } = store.node(node)
        else {
            return Err(Wrong::Malformed);
        };
        let arguments = store.list(arguments);
        // Each argument that is a type, by its answer.
        let standing = Values::new(run);
        let (rest, answers) = {
            let mut answers = answers.iter();
            for (position, known) in types {
                let answer = match known {
                    Some(answer) => *answer,
                    None => *answers.next().ok_or(Wrong::Malformed)?,
                };
                let stands = match property {
                    // A type that does not stand where it is read gives the
                    // whole its failure.
                    Property::Positive if answer == 0 && known.is_none() => {
                        return Ok(Next::Answer(0));
                    }
                    Property::Class | Property::Fields => TypeClass::of_word(answer).known(),
                    _ => true,
                };
                if stands {
                    standing.push(run, (*position, answer));
                }
            }
            let standing = standing.read(&run);
            let stood = |position: usize| standing.iter().any(|(at, _)| *at == position);
            let rest: Vec<Value> = arguments
                .iter()
                .enumerate()
                .filter(|(position, _)| !stood(*position))
                .map(|(_, argument)| *argument)
                .collect();
            let answers: Vec<u64> = standing.iter().map(|(_, answer)| *answer).collect();
            (Values::of(run, &rest), Values::of(run, &answers))
        };
        let Key {
            renamed,
            standing: stands,
            asked: key,
            renaming,
        } = self.keyed(rest, answers).await?;
        let standing = standing.read(&run);
        let stood = |position: usize| standing.iter().any(|(at, _)| *at == position);
        let (mut renamed, mut stands) = (renamed.into_iter(), stands.into_iter());
        let arguments: Vec<Value> = (0..arguments.len())
            .map(|position| match stood(position) {
                true => stands.next(),
                false => renamed.next(),
            })
            .collect::<Option<_>>()
            .ok_or(Wrong::Malformed)?;
        let type_ = store.value(Node::Rigid {
            global,
            instance,
            arguments: store.values(&arguments),
        });
        // The bounds a `type` reaches are values of the key, read back.
        let then = match property {
            Property::Depth => Then::Renamed(renaming),
            _ => Then::Same,
        };
        Ok(Next::Ask(
            vec![Asking::Former(PropertyAsked { type_, ..key })],
            then,
        ))
    }

    /// The key that reads `values` and the facts, and one variable more
    /// for each of `answers`, that stands for a type of that answer.
    #[waits]
    fn keyed(self, values: Values<Value>, answers: Values<u64>) -> Result<Key, Wrong> {
        let store = self.store();
        // The variables the values mention, and those their types
        // mention, which stand as variables of no known type.
        let collected = Owned::new(run, Visitor::Collected(Vec::new()));
        for value in values {
            self.visit(value, collected).await?;
        }
        let facts = store.list(self.asked.facts);
        for at in 0..facts.len() {
            self.visit(facts[at], collected).await?;
        }
        let depth = self.depth();
        let levels = Values::of(run, &collected_levels(collected.get(run)));
        let direct = levels.len(run);
        let types = Values::new(run);
        for at in 0..direct {
            let level = levels.get(run, at);
            let index = depth.checked_sub(level + 1).ok_or(Wrong::Malformed)?;
            let type_ = self
                .world
                .type_of(self.asked.context, index)
                .ok_or(Wrong::Malformed)?;
            self.visit(type_, collected).await?;
            types.push(run, (level, type_));
        }
        let (renamed_visitor, renaming_list) = {
            let mut levels = collected_levels(collected.get(run));
            levels.sort_unstable();
            let renaming: Vec<(u32, u32)> = levels
                .iter()
                .enumerate()
                .map(|(new, old)| (*old, new as u32))
                .collect();
            (
                Owned::new(run, Visitor::Renamed(renaming.clone())),
                Values::of(run, &renaming),
            )
        };
        let sort = store.value(Node::Sort {
            class: None,
            level: store.lowest(),
        });
        // The context of the key: the variables renamed, then one for
        // each type that stands by its answer.
        let mut context = Context::EMPTY;
        let stands = Values::new(run);
        let outer = self.world.stands(self.asked.standing);
        for at in 0..renaming_list.len(run) {
            let (old, new) = renaming_list.get(run, at);
            let found = types
                .read(&run)
                .iter()
                .find(|(level, _)| *level == old)
                .map(|(_, type_)| *type_);
            let type_ = match found {
                Some(type_) => self.visit(type_, renamed_visitor).await?,
                None => sort,
            };
            context = self.world.bind(context, type_, None);
            if let Some(stand) = outer.iter().find(|stand| stand.level == old) {
                stands.push(
                    run,
                    Stand {
                        level: new,
                        answer: stand.answer,
                    },
                );
            }
        }
        let standing = Values::new(run);
        for answer in answers.read(&run) {
            let level = self.world.depth(context);
            standing.push(run, store.variable(level));
            stands.push(
                run,
                Stand {
                    level,
                    answer: *answer,
                },
            );
            context = self.world.bind(context, sort, None);
        }
        let renamed = Values::new(run);
        for value in values {
            let value = self.visit(value, renamed_visitor).await?;
            renamed.push(run, value);
        }
        let renamed_facts = Values::new(run);
        for at in 0..facts.len() {
            let fact = self.visit(facts[at], renamed_visitor).await?;
            renamed_facts.push(run, fact);
        }
        let key = PropertyAsked {
            property: self.asked.property,
            type_: self.asked.type_,
            context,
            clock: self.asked.clock,
            facts: store.values(renamed_facts.read(&run)),
            standing: self.world.standing_of(stands.read(&run).to_vec()),
            inside: None,
            matching: super::Matching::NONE,
        };
        Ok(Key {
            renamed: renamed.read(&run).to_vec(),
            standing: standing.read(&run).to_vec(),
            asked: key,
            renaming: renaming_list.read(&run).to_vec(),
        })
    }

    /// Whether a member is a `type` of the block in work: one of those
    /// being declared.
    pub(super) fn being_declared(&self, global: Global) -> bool {
        global.source == Source::Work
            && matches!(
                self.world.block.declaration(global.member),
                Some(Declaration::Former { .. })
            )
    }

    /// Whether a member names a `type` being declared: it is one, or a
    /// definition of the block in work whose type or body mentions one,
    /// itself or through the definitions of the block it mentions.
    fn names_declared(&self, global: Global) -> bool {
        if self.being_declared(global) {
            return true;
        }
        if global.source != Source::Work {
            return false;
        }
        let block = self.world.block;
        let mut seen = vec![global.member];
        let mut members = vec![global.member];
        while let Some(member) = members.pop() {
            let Some(Declaration::Definition { type_, body }) = block.declaration(member) else {
                continue;
            };
            let mut terms = vec![type_, body];
            while let Some(term) = terms.pop() {
                let form = block.form(term);
                if let Form::Mention(Target::Own(named), _) = form {
                    let named_global = Global {
                        source: Source::Work,
                        member: named,
                    };
                    if self.being_declared(named_global) {
                        return true;
                    }
                    if !seen.contains(&named) {
                        seen.push(named);
                        members.push(named);
                    }
                }
                form.parts(|branch| block.branch_form(branch), &mut |part, _| {
                    terms.push(part);
                });
            }
        }
        false
    }

    /// Whether a value names a `type` being declared, or a variable that
    /// stands for a type that holds one.
    #[waits]
    pub(super) fn mentions_declared(self, value: Value) -> Result<bool, Wrong> {
        let seen = Owned::new(run, Visitor::Declared { found: false });
        self.visit(value, seen).await?;
        Ok(seen.with(run, |seen| seen.found()))
    }
}

/// The levels a visit that collects them met, in the order met.
fn collected_levels(visitor: Visitor) -> Vec<u32> {
    match visitor {
        Visitor::Collected(levels) => levels,
        _ => Vec::new(),
    }
}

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
//! Each value of a key is read at its weak head: a key holds what an
//! argument is, not how it is written, so a `type` met again inside its
//! own fields at an argument equal to its own by conversion (`same(n)`
//! for `n`) is the same `type`. A closure keeps of its environment what
//! its term can see, so two closures that read the same values are one;
//! under its binders it is read as written.
//!
//! Time: one visit of each part of the arguments, the facts and the
//! types of the variables they mention, each at its weak head. Space: the values renamed.

use luminus_terms::{Declaration, Form, Read, Target, Term};

use super::class::TypeClass;
use super::{Asking, Next, Property, PropertyAsked, Stand, Then, Walk};
use crate::values::{
    Cast, Closure, Elimination, Environment, Family, Global, Head, Node, Resume, Source, Spine,
    StatementClosure, Value, Values, Waiting,
};
use crate::waiting::Work;
use crate::world::{Context, Wrong};

/// The variables a term reads of the scope around it, by their index
/// from the innermost, in order.
fn free_indices(
    work: &mut Work<'_>,
    block: &luminus_terms::Block,
    term: Term,
) -> Result<Vec<u32>, Wrong> {
    let mut read = Vec::new();
    let mut stack = vec![(term, 0)];
    while let Some((term, under)) = stack.pop() {
        work.step()?;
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

/// What a visit of a value does at what it meets.
pub(super) trait Visitor {
    /// The level a variable is read at.
    fn variable(&mut self, level: u32) -> Result<u32, Wrong>;
    /// A member a value names.
    fn global(&mut self, _: Global) {}
    /// The term of a closure, read under the values the visit gives it.
    fn term(&mut self, _: Source, _: Term) {}
    /// Whether each value is read at its weak head: a key reads what an
    /// argument is, not how it is written, so a `type` met again at an
    /// argument equal to its own by conversion is the same `type`.
    fn heads(&self) -> bool {
        false
    }
}

/// The variables a visit meets, their levels kept.
struct Collected(Vec<u32>);

impl Visitor for Collected {
    fn heads(&self) -> bool {
        true
    }

    fn variable(&mut self, level: u32) -> Result<u32, Wrong> {
        if !self.0.contains(&level) {
            self.0.push(level);
        }
        Ok(level)
    }
}

/// Each variable renamed as a list of pairs says.
struct Renamed<'a>(&'a [(u32, u32)]);

impl Visitor for Renamed<'_> {
    fn heads(&self) -> bool {
        true
    }

    fn variable(&mut self, level: u32) -> Result<u32, Wrong> {
        self.0
            .iter()
            .find(|(old, _)| *old == level)
            .map(|(_, new)| *new)
            .ok_or(Wrong::Malformed)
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

impl Walk<'_, '_> {
    /// `value` with each variable read at the level `visitor` gives it,
    /// each closure keeping of its environment what its term sees.
    pub(super) fn visit(
        &self,
        work: &mut Work<'_>,
        value: Value,
        visitor: &mut dyn Visitor,
    ) -> Result<Value, Wrong> {
        work.nested(|work| self.visit_node(work, value, visitor))
    }

    fn visit_node(
        &self,
        work: &mut Work<'_>,
        value: Value,
        visitor: &mut dyn Visitor,
    ) -> Result<Value, Wrong> {
        work.step()?;
        let value = match visitor.heads() {
            true => self.reader.weak_head(work, value)?,
            false => value,
        };
        let store = self.store();
        let node = match store.node(value) {
            Node::Sort { .. } | Node::Natural { .. } => return Ok(value),
            Node::FunctionType { kind, closure } => Node::FunctionType {
                kind,
                closure: self.visit_closure(work, closure, 0, visitor)?,
            },
            Node::Function { kind, closure } => Node::Function {
                kind,
                closure: self.visit_closure(work, closure, 0, visitor)?,
            },
            Node::TupleType(closure) => {
                Node::TupleType(self.visit_closure(work, closure, 0, visitor)?)
            }
            Node::Tuple(fields) => Node::Tuple(self.visit_values(work, fields, visitor)?),
            Node::Rigid {
                global,
                instance,
                arguments,
            } => {
                visitor.global(global);
                Node::Rigid {
                    global,
                    instance,
                    arguments: self.visit_values(work, arguments, visitor)?,
                }
            }
            Node::Proof { proposition } => Node::Proof {
                proposition: self.visit(work, proposition, visitor)?,
            },
            Node::Offset { natural, by, rest } => Node::Offset {
                natural,
                by,
                rest: self.visit(work, rest, visitor)?,
            },
            Node::Allocated { call, part } => Node::Allocated {
                call: self.visit(work, call, visitor)?,
                part,
            },
            Node::Word {
                type_,
                negative,
                magnitude,
            } => Node::Word {
                type_: self.visit(work, type_, visitor)?,
                negative,
                magnitude,
            },
            Node::Ap {
                family,
                left,
                right,
            } => Node::Ap {
                family: self.visit(work, family, visitor)?,
                left: self.visit(work, left, visitor)?,
                right: self.visit(work, right, visitor)?,
            },
            Node::Family(id) => {
                let family = match store.family_of(id) {
                    Family::Binder {
                        closure,
                        given,
                        index,
                    } => Family::Binder {
                        closure: self.visit_closure(work, closure, 0, visitor)?,
                        given: self.visit_values(work, given, visitor)?,
                        index,
                    },
                    Family::Pointwise {
                        equal,
                        closure,
                        left,
                        right,
                    } => {
                        visitor.global(equal.0);
                        Family::Pointwise {
                            equal,
                            closure: self.visit_closure(work, closure, 0, visitor)?,
                            left: self.visit(work, left, visitor)?,
                            right: self.visit(work, right, visitor)?,
                        }
                    }
                    Family::Part {
                        equal,
                        sort,
                        left,
                        right,
                        index,
                    } => {
                        visitor.global(equal.0);
                        Family::Part {
                            equal,
                            sort: self.visit(work, sort, visitor)?,
                            left: (
                                self.visit_closure(work, left.0, 0, visitor)?,
                                self.visit_values(work, left.1, visitor)?,
                            ),
                            right: (
                                self.visit_closure(work, right.0, 0, visitor)?,
                                self.visit_values(work, right.1, visitor)?,
                            ),
                            index,
                        }
                    }
                };
                return Ok(store.family(family));
            }
            Node::Waits { head, spine } => {
                let head = match head {
                    Head::Variable(level) => Head::Variable(visitor.variable(level)?),
                    Head::Global(global, instance) => {
                        visitor.global(global);
                        Head::Global(global, instance)
                    }
                    Head::Join(statement) => {
                        Head::Join(self.visit_statement(work, statement, visitor)?)
                    }
                    Head::Cast(cast) => Head::Cast(Cast {
                        from: self.visit(work, cast.from, visitor)?,
                        to: self.visit(work, cast.to, visitor)?,
                        value: self.visit(work, cast.value, visitor)?,
                    }),
                    Head::Moved(closure) => {
                        Head::Moved(self.visit_closure(work, closure, 0, visitor)?)
                    }
                    Head::Repeated(closure) => {
                        Head::Repeated(self.visit_closure(work, closure, 0, visitor)?)
                    }
                    Head::Unanswered(id) => {
                        let waiting = store.waiting_of(id);
                        let resume = match waiting.resume {
                            Resume::Value(stands) => {
                                Resume::Value(self.visit(work, stands, visitor)?)
                            }
                            Resume::Closure(closure) => {
                                Resume::Closure(self.visit_closure(work, closure, 0, visitor)?)
                            }
                        };
                        Head::Unanswered(store.waitings.intern(Waiting { resume, ..waiting }))
                    }
                };
                let mut rebuilt = Spine::NONE;
                for elimination in store.eliminations(spine) {
                    let elimination = match elimination {
                        Elimination::Apply(arguments) => {
                            Elimination::Apply(self.visit_values(work, arguments, visitor)?)
                        }
                        Elimination::Project(field) => Elimination::Project(field),
                        Elimination::Match(closure) => {
                            Elimination::Match(self.visit_closure(work, closure, 0, visitor)?)
                        }
                        Elimination::Take(statement) => {
                            Elimination::Take(self.visit_statement(work, statement, visitor)?)
                        }
                        Elimination::Field { type_, field } => Elimination::Field {
                            type_: self.visit(work, type_, visitor)?,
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

    fn visit_values(
        &self,
        work: &mut Work<'_>,
        values: Values,
        visitor: &mut dyn Visitor,
    ) -> Result<Values, Wrong> {
        let mut visited = Vec::new();
        for value in self.store().list(values).to_vec() {
            visited.push(self.visit(work, value, visitor)?);
        }
        Ok(self.store().values(&visited))
    }

    /// A closure, keeping of its environment the values its term reads,
    /// and the first `more` beyond its free range: each value it does
    /// not read is the lowest sort, which stands for nothing.
    fn visit_closure(
        &self,
        work: &mut Work<'_>,
        closure: Closure,
        more: u32,
        visitor: &mut dyn Visitor,
    ) -> Result<Closure, Wrong> {
        let store = self.store();
        visitor.term(closure.source, closure.term);
        let block = self.world.source(closure.source);
        let range = block.free_range(closure.term) + more;
        let read = if more == 0 {
            free_indices(work, block, closure.term)?
        } else {
            (0..range).collect()
        };
        let unread = store.value(Node::Sort {
            class: None,
            level: store.lowest(),
        });
        let mut values = Vec::with_capacity(range as usize);
        for index in (0..range).rev() {
            if read.binary_search(&index).is_err() {
                values.push(unread);
                continue;
            }
            let value = store
                .lookup(closure.environment, index)
                .ok_or(Wrong::Malformed)?;
            values.push(self.visit(work, value, visitor)?);
        }
        let environment = values
            .into_iter()
            .fold(Environment::EMPTY, |environment, value| {
                store.push(environment, value)
            });
        Ok(Closure {
            environment,
            ..closure
        })
    }

    fn visit_statement(
        &self,
        work: &mut Work<'_>,
        statement: crate::values::Statement,
        visitor: &mut dyn Visitor,
    ) -> Result<crate::values::Statement, Wrong> {
        let store = self.store();
        let read = store.statement_closure(statement);
        let closure = self.visit_closure(work, read.closure, read.before, visitor)?;
        Ok(store.statement(StatementClosure { closure, ..read }))
    }

    /// A `type` at its arguments asked at its key, the answers of its
    /// arguments that are types given.
    pub(super) fn former_key(
        &self,
        work: &mut Work<'_>,
        node: Value,
        types: &[(usize, Option<u64>)],
        answers: &[u64],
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
        let arguments = store.list(arguments).to_vec();
        // Each argument that is a type, by its answer.
        let mut answers = answers.iter();
        let mut standing: Vec<(usize, u64)> = Vec::new();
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
                standing.push((*position, answer));
            }
        }
        let stood = |position: usize| standing.iter().find(|(at, _)| *at == position);
        let rest: Vec<Value> = arguments
            .iter()
            .enumerate()
            .filter(|(position, _)| stood(*position).is_none())
            .map(|(_, argument)| *argument)
            .collect();
        let answers: Vec<u64> = standing.iter().map(|(_, answer)| *answer).collect();
        let Key {
            renamed,
            standing: stands,
            asked: key,
            renaming,
        } = self.keyed(work, &rest, &answers)?;
        let (mut renamed, mut stands) = (renamed.into_iter(), stands.into_iter());
        let arguments: Vec<Value> = (0..arguments.len())
            .map(|position| match stood(position) {
                Some(_) => stands.next(),
                None => renamed.next(),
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
    fn keyed(&self, work: &mut Work<'_>, values: &[Value], answers: &[u64]) -> Result<Key, Wrong> {
        let store = self.store();
        // The variables the values mention, and those their types
        // mention, which stand as variables of no known type.
        let mut collected = Collected(Vec::new());
        for value in values {
            self.visit(work, *value, &mut collected)?;
        }
        for fact in store.list(self.asked.facts).to_vec() {
            self.visit(work, fact, &mut collected)?;
        }
        let depth = self.depth();
        let direct = collected.0.len();
        let mut types = Vec::with_capacity(direct);
        for at in 0..direct {
            let level = collected.0[at];
            let index = depth.checked_sub(level + 1).ok_or(Wrong::Malformed)?;
            let type_ = self
                .world
                .type_of(self.asked.context, index)
                .ok_or(Wrong::Malformed)?;
            self.visit(work, type_, &mut collected)?;
            types.push((level, type_));
        }
        let mut levels = collected.0;
        levels.sort_unstable();
        let renaming: Vec<(u32, u32)> = levels
            .iter()
            .enumerate()
            .map(|(new, old)| (*old, new as u32))
            .collect();
        let sort = store.value(Node::Sort {
            class: None,
            level: store.lowest(),
        });
        // The context of the key: the variables renamed, then one for
        // each type that stands by its answer.
        let mut context = Context::EMPTY;
        let mut stands = Vec::new();
        let outer = self.world.stands(self.asked.standing);
        for (old, new) in &renaming {
            let type_ = match types.iter().find(|(level, _)| level == old) {
                Some((_, type_)) => self.visit(work, *type_, &mut Renamed(&renaming))?,
                None => sort,
            };
            context = self.world.bind(context, type_, None);
            if let Some(stand) = outer.iter().find(|stand| stand.level == *old) {
                stands.push(Stand {
                    level: *new,
                    answer: stand.answer,
                });
            }
        }
        let mut standing = Vec::with_capacity(answers.len());
        for answer in answers {
            let level = self.world.depth(context);
            standing.push(store.variable(level));
            stands.push(Stand {
                level,
                answer: *answer,
            });
            context = self.world.bind(context, sort, None);
        }
        let mut renamed = Vec::with_capacity(values.len());
        for value in values {
            renamed.push(self.visit(work, *value, &mut Renamed(&renaming))?);
        }
        let mut facts = Vec::new();
        for fact in store.list(self.asked.facts).to_vec() {
            facts.push(self.visit(work, fact, &mut Renamed(&renaming))?);
        }
        let key = PropertyAsked {
            property: self.asked.property,
            type_: self.asked.type_,
            context,
            clock: self.asked.clock,
            facts: store.values(&facts),
            standing: self.world.standing_of(stands),
            inside: None,
            matching: super::Matching::NONE,
        };
        Ok(Key {
            renamed,
            standing,
            asked: key,
            renaming,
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

    /// Whether a value mentions no variable.
    pub(super) fn closed(&self, work: &mut Work<'_>, value: Value) -> Result<bool, Wrong> {
        let mut collected = Collected(Vec::new());
        self.visit(work, value, &mut collected)?;
        Ok(collected.0.is_empty())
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
    pub(super) fn mentions_declared(
        &self,
        work: &mut Work<'_>,
        value: Value,
    ) -> Result<bool, Wrong> {
        let mut seen = Declared {
            walk: self,
            found: false,
        };
        self.visit(work, value, &mut seen)?;
        Ok(seen.found)
    }
}

/// Whether a visit meets a `type` being declared.
struct Declared<'a, 'w, 'b> {
    walk: &'a Walk<'w, 'b>,
    found: bool,
}

impl Visitor for Declared<'_, '_, '_> {
    fn variable(&mut self, level: u32) -> Result<u32, Wrong> {
        let stands = self.walk.world.stands(self.walk.asked.standing);
        if stands
            .iter()
            .any(|stand| stand.level == level && stand.answer == 1)
        {
            self.found = true;
        }
        Ok(level)
    }

    fn global(&mut self, global: Global) {
        self.found |= self.walk.names_declared(global);
    }

    // A term of the block in work names one where it mentions it.
    fn term(&mut self, source: Source, term: Term) {
        if source != Source::Work || self.found {
            return;
        }
        let block = self.walk.world.block;
        let mut stack = vec![term];
        while let Some(term) = stack.pop() {
            let form = block.form(term);
            if let Form::Mention(Target::Own(member), _) = form
                && self.walk.names_declared(Global {
                    source: Source::Work,
                    member,
                })
            {
                self.found = true;
                return;
            }
            form.parts(|branch| block.branch_form(branch), &mut |part, _| {
                stack.push(part)
            });
        }
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use luminus_terms::{Binder, Block, Default, Kind, Member, Target, Term, TermBuilder};

    use crate::{Verdict, admit};

    fn binder(type_: Term) -> Binder {
        Binder {
            type_,
            name: None,
            mark: None,
            constant: false,
            default: Default::Written,
        }
    }

    /// A block of `Natural` and `same = function (n: Natural) -> Natural
    /// { n }`, which the block that declares `Tree` imports.
    fn natural() -> (Arc<Block>, [Member; 3]) {
        let mut builder = TermBuilder::new();
        let [natural, zero, successor, same] = std::array::from_fn(|_| builder.reserve());
        let site = builder.site();
        let sort = builder.sort(None, Some(site));
        builder.former(natural, sort, 0, None);
        let natural_type = builder.mention(Target::Own(natural), None);
        builder.constructor(zero, natural, natural_type);
        let predecessor = builder.bind();
        let type_ = builder.function_type(
            Kind::Erased,
            &[(predecessor, binder(natural_type))],
            natural_type,
        );
        builder.constructor(successor, natural, type_);
        let n = builder.bind();
        let type_ = builder.function_type(Kind::Runs, &[(n, binder(natural_type))], natural_type);
        let n = builder.bind();
        let body = builder.variable(n);
        let function = builder.function(Kind::Runs, &[(n, binder(natural_type))], body);
        builder.define(same, type_, function);
        builder.close_cycle(&[(same, &[], Box::default())]);
        (Arc::new(builder.freeze().unwrap()), [natural, zero, same])
    }

    /// `Tree(n: Natural) { Leaf, Node(left: Self(N), right: Self(n)) }`
    /// with `N` written `same(n)` where `convertible`, `n` otherwise; and
    /// `leaf: Tree(.Zero) = .Leaf`.
    fn tree(convertible: bool) -> Block {
        let (imported, [natural, zero, same]) = natural();
        let mut builder = TermBuilder::new();
        let [natural, zero, same] =
            [natural, zero, same].map(|member| builder.import(&imported, member));
        let [tree, leaf, node, value] = std::array::from_fn(|_| builder.reserve());
        let natural_type = builder.mention(natural, None);
        let site = builder.site();
        let sort = builder.sort(None, Some(site));
        let n = builder.bind();
        let type_ = builder.function_type(Kind::Erased, &[(n, binder(natural_type))], sort);
        builder.former(tree, type_, 1, None);
        let tree_at = |builder: &mut TermBuilder, argument: Term| {
            let former = builder.mention(Target::Own(tree), None);
            builder.application(former, &[argument])
        };
        let n = builder.bind();
        let argument = builder.variable(n);
        let result = tree_at(&mut builder, argument);
        let type_ = builder.function_type(Kind::Erased, &[(n, binder(natural_type))], result);
        builder.constructor(leaf, tree, type_);
        let n = builder.bind();
        let argument = match convertible {
            true => {
                let same = builder.mention(same, None);
                let n = builder.variable(n);
                builder.application(same, &[n])
            }
            false => builder.variable(n),
        };
        let left_type = tree_at(&mut builder, argument);
        let left = builder.bind();
        let argument = builder.variable(n);
        let right_type = tree_at(&mut builder, argument);
        let right = builder.bind();
        let argument = builder.variable(n);
        let result = tree_at(&mut builder, argument);
        let type_ = builder.function_type(
            Kind::Erased,
            &[
                (n, binder(natural_type)),
                (left, binder(left_type)),
                (right, binder(right_type)),
            ],
            result,
        );
        builder.constructor(node, tree, type_);

        let zero_value = builder.mention(zero, None);
        let type_ = tree_at(&mut builder, zero_value);
        let leaf_function = builder.mention(Target::Own(leaf), None);
        let zero_value = builder.mention(zero, None);
        let body = builder.application(leaf_function, &[zero_value]);
        builder.define(value, type_, body);
        builder.close_cycle(&[(value, &[], Box::default())]);
        builder.freeze().unwrap()
    }

    /// A `type` met again inside its own fields at an argument equal by
    /// conversion to its own is the same `type`: its key reads what the
    /// argument is, not how it is written.
    #[test]
    fn a_type_met_again_at_an_argument_equal_by_conversion_is_itself() {
        assert_eq!(admit(&tree(false)), Verdict::Admitted);
        assert_eq!(admit(&tree(true)), Verdict::Admitted);
    }
}

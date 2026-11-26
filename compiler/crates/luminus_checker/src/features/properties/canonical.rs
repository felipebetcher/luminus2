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

use luminus_terms::{Declaration, Form, Member, Target, Term};

use super::class::TypeClass;
use luminus_rules::{FrozenArray, InRun, Region, Spent, waits};

use super::{Asking, Next, PartAnswer, Property, PropertyAsked, Stand, Then, Walk};
use crate::values::{
    Cast, Closure, Elimination, Environment, Family, Global, Head, Node, Source, Spine,
    StatementClosure, Value, Values as ValueList, Waiting,
};
use crate::world::{Context, Wrong};

/// The variables a term reads of the scope around it, by their index
/// from the innermost, in order.
fn free_indices(
    region: Region<'_>,
    block: crate::sources::SourceTerms<'_>,
    term: Term,
) -> Result<Vec<u32>, Wrong> {
    let mut read = Vec::new();
    let mut stack = vec![(term, 0)];
    while let Some((term, under)) = stack.pop() {
        region.spend(1).map_err(|Spent| Wrong::Bound)?;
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

/// What a visit of a value does at what it meets, and what it found: each
/// visit takes it and gives back the one it changed.
#[derive(Clone, Copy)]
pub(super) enum Visitor<'w> {
    /// The variables met, their levels kept in the order met.
    Collected(FrozenArray<'w, u32>),
    /// Each variable renamed as the pairs, old level to new, say.
    Renamed(&'w [(u32, u32)]),
    /// Each variable read at the level the pairs renamed it from.
    Back(&'w [(u32, u32)]),
    /// Whether a variable at or above `level` is met.
    Above { level: u32, found: bool },
    /// Whether `member` is met.
    Names { member: Global, found: bool },
    /// Whether a variable that stands for a type that holds a `type`
    /// being declared is met, and the members of the block in work met,
    /// each once, of which the caller asks whether they name one
    /// (`Walk::names_declared`), a question that waits.
    Declared {
        found: bool,
        met: FrozenArray<'w, Member>,
    },
}

impl<'w> Visitor<'w> {
    /// Whether the visit found what it looks for.
    pub(super) fn found(self) -> bool {
        match self {
            Visitor::Above { found, .. }
            | Visitor::Names { found, .. }
            | Visitor::Declared { found, .. } => found,
            Visitor::Collected(_) | Visitor::Renamed(_) | Visitor::Back(_) => false,
        }
    }

    /// The levels a visit that collects them met, in the order met.
    fn collected(self) -> &'w [u32] {
        match self {
            Visitor::Collected(levels) => levels.read(),
            _ => &[],
        }
    }

    /// The level a variable is read at.
    fn variable(&mut self, walk: Walk<'w, '_>, level: u32) -> Result<u32, Wrong> {
        match self {
            Visitor::Collected(levels) => {
                if !levels.contains(&level) {
                    *levels = levels.push(walk, level);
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
            Visitor::Declared { found, .. } => {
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
    fn global(&mut self, walk: &Walk<'w, '_>, global: Global) {
        match self {
            Visitor::Names { member, found } => *found |= global == *member,
            Visitor::Declared { met, .. } if global.source == Source::Work => {
                met_member(walk, met, global.member);
            }
            _ => {}
        }
    }

    /// The term of a closure, read under the values the visit gives it:
    /// a term of the block in work names a `type` being declared where it
    /// mentions it.
    fn term(&mut self, walk: &Walk<'w, '_>, source: Source, term: Term) {
        let Visitor::Declared { found, met } = self else {
            return;
        };
        if source.members() != Source::Work || *found {
            return;
        }
        for member in members_mentioned(walk.world.source(source), &[term]) {
            met_member(walk, met, member);
        }
    }
}

/// Adds `member` to `met`, where it is not there yet.
fn met_member<'w>(walk: &Walk<'w, '_>, met: &mut FrozenArray<'w, Member>, member: Member) {
    if !met.read().contains(&member) {
        *met = met.push(*walk, member);
    }
}

/// The members of their own block `terms` mention, each once, in the
/// order met.
fn members_mentioned(block: crate::sources::SourceTerms<'_>, terms: &[Term]) -> Vec<Member> {
    let mut found = Vec::new();
    let mut stack = terms.to_vec();
    while let Some(term) = stack.pop() {
        let form = block.form(term);
        if let Form::Mention(Target::Own(member), _) = form
            && !found.contains(&member)
        {
            found.push(member);
        }
        form.parts(|branch| block.branch_form(branch), &mut |part, _| {
            stack.push(part)
        });
    }
    found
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
    /// each closure keeping of its environment what its term sees; and
    /// the visitor, changed by what the visit met.
    #[waits]
    pub(super) fn visit(
        self,
        value: Value,
        visitor: Visitor<'w>,
    ) -> Result<(Value, Visitor<'w>), Wrong> {
        // A visitor that answers whether it met something reads a hole as
        // what it was told, waited on until then; one that writes the
        // value again keeps the hole and its scope.
        let store = self.store();
        let (value, node) = match visitor {
            Visitor::Above { .. } | Visitor::Names { .. } | Visitor::Declared { .. } => {
                let read = self.reader.holes_read(value).await?;
                (read.value(), Node::from(store.node(read)))
            }
            Visitor::Collected(_) | Visitor::Renamed(_) | Visitor::Back(_) => {
                (value, store.node_as_it_stands(value))
            }
        };
        let mut visitor = visitor;
        let node = match node {
            Node::Sort { .. } | Node::Natural { .. } => return Ok((value, visitor)),
            Node::FunctionType { kind, closure } => {
                let (closure, after) = self.visit_closure(closure, 0, visitor).await?;
                visitor = after;
                Node::FunctionType { kind, closure }
            }
            Node::Function { kind, closure } => {
                let (closure, after) = self.visit_closure(closure, 0, visitor).await?;
                visitor = after;
                Node::Function { kind, closure }
            }
            Node::TupleType(closure) => {
                let (closure, after) = self.visit_closure(closure, 0, visitor).await?;
                visitor = after;
                Node::TupleType(closure)
            }
            Node::Tuple(fields) => {
                let (fields, after) = self.visit_values(fields, visitor).await?;
                visitor = after;
                Node::Tuple(fields)
            }
            Node::Rigid {
                global,
                instance,
                arguments,
            } => {
                visitor.global(&self, global);
                let (arguments, after) = self.visit_values(arguments, visitor).await?;
                visitor = after;
                Node::Rigid {
                    global,
                    instance,
                    arguments,
                }
            }
            Node::Proof { proposition } => {
                let (proposition, after) = self.visit(proposition, visitor).await?;
                visitor = after;
                Node::Proof { proposition }
            }
            Node::Offset { natural, by, rest } => {
                let (rest, after) = self.visit(rest, visitor).await?;
                visitor = after;
                Node::Offset { natural, by, rest }
            }
            Node::Allocated { call, part } => {
                let (call, after) = self.visit(call, visitor).await?;
                visitor = after;
                Node::Allocated { call, part }
            }
            Node::Word {
                type_,
                negative,
                magnitude,
            } => {
                let (type_, after) = self.visit(type_, visitor).await?;
                visitor = after;
                Node::Word {
                    type_,
                    negative,
                    magnitude,
                }
            }
            Node::Ap {
                family,
                left,
                right,
            } => {
                let (family, after) = self.visit(family, visitor).await?;
                let (left, after) = self.visit(left, after).await?;
                let (right, after) = self.visit(right, after).await?;
                visitor = after;
                Node::Ap {
                    family,
                    left,
                    right,
                }
            }
            Node::Family(id) => {
                let family = match store.family_of(id) {
                    Family::Binder {
                        closure,
                        given,
                        index,
                    } => {
                        let (closure, after) = self.visit_closure(closure, 0, visitor).await?;
                        let (given, after) = self.visit_values(given, after).await?;
                        visitor = after;
                        Family::Binder {
                            closure,
                            given,
                            index,
                        }
                    }
                    Family::Pointwise {
                        equal,
                        closure,
                        left,
                        right,
                    } => {
                        visitor.global(&self, equal.0);
                        let (closure, after) = self.visit_closure(closure, 0, visitor).await?;
                        let (left, after) = self.visit(left, after).await?;
                        let (right, after) = self.visit(right, after).await?;
                        visitor = after;
                        Family::Pointwise {
                            equal,
                            closure,
                            left,
                            right,
                        }
                    }
                    Family::Part {
                        equal,
                        sort,
                        left,
                        right,
                        index,
                    } => {
                        visitor.global(&self, equal.0);
                        let (sort, after) = self.visit(sort, visitor).await?;
                        let (left_closure, after) = self.visit_closure(left.0, 0, after).await?;
                        let (left_given, after) = self.visit_values(left.1, after).await?;
                        let (right_closure, after) = self.visit_closure(right.0, 0, after).await?;
                        let (right_given, after) = self.visit_values(right.1, after).await?;
                        visitor = after;
                        Family::Part {
                            equal,
                            sort,
                            left: (left_closure, left_given),
                            right: (right_closure, right_given),
                            index,
                        }
                    }
                };
                return Ok((store.family(family), visitor));
            }
            Node::Waits { head, spine } => {
                let head = match head {
                    Waiting::Head(head) => Waiting::Head(match head {
                        Head::Variable(level) => Head::Variable(visitor.variable(self, level)?),
                        Head::Global(global, instance) => {
                            visitor.global(&self, global);
                            Head::Global(global, instance)
                        }
                        Head::Join(statement) => {
                            let (statement, after) =
                                self.visit_statement(statement, visitor).await?;
                            visitor = after;
                            Head::Join(statement)
                        }
                        Head::Cast(cast) => {
                            let (from, after) = self.visit(cast.from, visitor).await?;
                            let (to, after) = self.visit(cast.to, after).await?;
                            let (value, after) = self.visit(cast.value, after).await?;
                            visitor = after;
                            Head::Cast(Cast { from, to, value })
                        }
                        Head::Moved(closure) => {
                            let (closure, after) = self.visit_closure(closure, 0, visitor).await?;
                            visitor = after;
                            Head::Moved(closure)
                        }
                        Head::Repeated(closure) => {
                            let (closure, after) = self.visit_closure(closure, 0, visitor).await?;
                            visitor = after;
                            Head::Repeated(closure)
                        }
                        Head::Decided(closure) => {
                            let (closure, after) = self.visit_closure(closure, 0, visitor).await?;
                            visitor = after;
                            Head::Decided(closure)
                        }
                    }),
                    // A hole a walk that writes the value again meets: kept
                    // as it stands, what it reads renamed.
                    Waiting::KindHole { hole, closure } => {
                        let (closure, after) = self.visit_closure(closure, 0, visitor).await?;
                        visitor = after;
                        Waiting::KindHole { hole, closure }
                    }
                    Waiting::Hole { hole, scope } => {
                        let values = self.freeze(&store.environment_values(scope));
                        let mut rebuilt = Environment::EMPTY;
                        for &value in values {
                            let (value, after) = self.visit(value, visitor).await?;
                            visitor = after;
                            rebuilt = store.push(rebuilt, value);
                        }
                        Waiting::Hole {
                            hole,
                            scope: rebuilt,
                        }
                    }
                };
                let eliminations = self.freeze(&store.eliminations(spine));
                let mut rebuilt = Spine::NONE;
                for &elimination in eliminations {
                    let elimination = match elimination {
                        Elimination::Apply(arguments) => {
                            let (arguments, after) = self.visit_values(arguments, visitor).await?;
                            visitor = after;
                            Elimination::Apply(arguments)
                        }
                        Elimination::Project(field) => Elimination::Project(field),
                        Elimination::Match(closure) => {
                            let (closure, after) = self.visit_closure(closure, 0, visitor).await?;
                            visitor = after;
                            Elimination::Match(closure)
                        }
                        Elimination::Take(statement) => {
                            let (statement, after) =
                                self.visit_statement(statement, visitor).await?;
                            visitor = after;
                            Elimination::Take(statement)
                        }
                        Elimination::Field { type_, field } => {
                            let (type_, after) = self.visit(type_, visitor).await?;
                            visitor = after;
                            Elimination::Field { type_, field }
                        }
                    };
                    rebuilt = store.extend(rebuilt, elimination);
                }
                Node::Waits {
                    head,
                    spine: rebuilt,
                }
            }
        };
        Ok((store.value(node), visitor))
    }

    #[waits]
    fn visit_values(
        self,
        values: ValueList,
        visitor: Visitor<'w>,
    ) -> Result<(ValueList, Visitor<'w>), Wrong> {
        let (visited, visitor) = self.visit_each(self.store().list(values), visitor).await?;
        Ok((self.store().values(visited.read()), visitor))
    }

    /// Each of `values` visited, in order.
    #[waits]
    fn visit_each(
        self,
        values: &'w [Value],
        visitor: Visitor<'w>,
    ) -> Result<(FrozenArray<'w, Value>, Visitor<'w>), Wrong> {
        let mut visitor = visitor;
        let mut visited = FrozenArray::new();
        for &value in values {
            let (value, after) = self.visit(value, visitor).await?;
            visitor = after;
            visited = visited.push(self, value);
        }
        Ok((visited, visitor))
    }

    /// A closure, keeping of its environment the values its term reads,
    /// and the first `more` beyond its free range: each value it does
    /// not read is the lowest sort, which stands for nothing.
    #[waits]
    fn visit_closure(
        self,
        closure: Closure,
        more: u32,
        visitor: Visitor<'w>,
    ) -> Result<(Closure, Visitor<'w>), Wrong> {
        let store = self.store();
        let mut visitor = visitor;
        visitor.term(&self, closure.source, closure.term);
        let block = self.world.source(closure.source);
        let range = block.free_range(closure.term) + more;
        // With `more`, each value of the range is read.
        let read: Option<&'w [u32]> = if more == 0 {
            Some(self.freeze(&free_indices(self.reader.region, block, closure.term)?))
        } else {
            None
        };
        let unread = store.value(Node::Sort {
            class: None,
            level: store.lowest(),
        });
        let mut environment = Environment::EMPTY;
        for back in 0..range {
            let index = range - 1 - back;
            if read.is_some_and(|read| read.binary_search(&index).is_err()) {
                environment = store.push(environment, unread);
                continue;
            }
            let value = store
                .lookup(closure.environment, index)
                .ok_or(Wrong::Malformed)?;
            let (value, after) = self.visit(value, visitor).await?;
            visitor = after;
            environment = store.push(environment, value);
        }
        Ok((
            Closure {
                environment,
                ..closure
            },
            visitor,
        ))
    }

    #[waits]
    fn visit_statement(
        self,
        statement: crate::values::Statement,
        visitor: Visitor<'w>,
    ) -> Result<(crate::values::Statement, Visitor<'w>), Wrong> {
        let store = self.store();
        let read = store.statement_closure(statement);
        let (closure, visitor) = self
            .visit_closure(read.closure, read.before, visitor)
            .await?;
        Ok((
            store.statement(StatementClosure { closure, ..read }),
            visitor,
        ))
    }

    /// A `type` at its arguments asked at its key, the answers of its
    /// arguments that are types given.
    #[waits]
    pub(super) fn former_key<'a>(
        self,
        node: Value,
        types: &'a [(usize, Option<u64>)],
        answers: &'a [PartAnswer],
    ) -> Result<Next, Wrong> {
        let property = self.asked.property;
        let store = self.store();
        let Node::Rigid {
            global,
            instance,
            arguments,
        } = store.node_as_it_stands(node)
        else {
            return Err(Wrong::Malformed);
        };
        let arguments = store.list(arguments);
        // Each argument that is a type, by its answer.
        let (standing, rest, answers) = {
            let mut standing = Vec::new();
            let mut answers = answers.iter();
            for (position, known) in types {
                let answer = match known {
                    Some(answer) => *answer,
                    None => answers.next().ok_or(Wrong::Malformed)?.number(),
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
            let stood = |position: usize| standing.iter().any(|(at, _)| *at == position);
            let rest: Vec<Value> = arguments
                .iter()
                .enumerate()
                .filter(|(position, _)| !stood(*position))
                .map(|(_, argument)| *argument)
                .collect();
            let answers: Vec<u64> = standing.iter().map(|(_, answer)| *answer).collect();
            (
                self.freeze(&standing),
                self.freeze(&rest),
                self.freeze(&answers),
            )
        };
        let Key {
            renamed,
            standing: stands,
            asked: key,
            renaming,
        } = self.keyed(rest, answers).await?;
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
    fn keyed(self, values: &'w [Value], answers: &'w [u64]) -> Result<Key, Wrong> {
        let store = self.store();
        // The variables the values mention, and those their types
        // mention, which stand as variables of no known type.
        let mut collected = Visitor::Collected(FrozenArray::new());
        for &value in values {
            collected = self.visit(value, collected).await?.1;
        }
        let facts = store.list(self.asked.facts);
        for &fact in facts {
            collected = self.visit(fact, collected).await?.1;
        }
        let depth = self.depth();
        let levels = collected.collected();
        let mut types = FrozenArray::new();
        for &level in levels {
            let index = depth.checked_sub(level + 1).ok_or(Wrong::Malformed)?;
            let type_ = self
                .world
                .type_of(self.asked.context, index)
                .ok_or(Wrong::Malformed)?;
            collected = self.visit(type_, collected).await?.1;
            types = types.push(self, (level, type_));
        }
        let renaming: &'w [(u32, u32)] = {
            let mut levels = collected.collected().to_vec();
            levels.sort_unstable();
            self.freeze_each(
                levels
                    .iter()
                    .enumerate()
                    .map(|(new, old)| (*old, new as u32)),
            )
        };
        let renamed_visitor = Visitor::Renamed(renaming);
        let sort = store.value(Node::Sort {
            class: None,
            level: store.lowest(),
        });
        // The context of the key: the variables renamed, then one for
        // each type that stands by its answer.
        let mut context = Context::EMPTY;
        let mut stands = FrozenArray::new();
        let outer = self.world.stands(self.asked.standing);
        for &(old, new) in renaming {
            let found = types
                .iter()
                .find(|(level, _)| *level == old)
                .map(|(_, type_)| *type_);
            let type_ = match found {
                Some(type_) => self.visit(type_, renamed_visitor).await?.0,
                None => sort,
            };
            context = self.world.bind(context, type_, None);
            if let Some(stand) = outer.iter().find(|stand| stand.level == old) {
                stands = stands.push(
                    self,
                    Stand {
                        level: new,
                        answer: stand.answer,
                    },
                );
            }
        }
        let standing = {
            let mut standing = Vec::with_capacity(answers.len());
            for answer in answers {
                let level = self.world.depth(context);
                standing.push(store.variable(level));
                stands = stands.push(
                    self,
                    Stand {
                        level,
                        answer: *answer,
                    },
                );
                context = self.world.bind(context, sort, None);
            }
            self.freeze(&standing)
        };
        let (renamed, _) = self.visit_each(values, renamed_visitor).await?;
        let (renamed_facts, _) = self.visit_each(facts, renamed_visitor).await?;
        let key = PropertyAsked {
            property: self.asked.property,
            type_: self.asked.type_,
            context,
            clock: self.asked.clock,
            facts: store.values(renamed_facts.read()),
            standing: self.world.standing_of(stands.to_vec()),
            inside: None,
            matching: super::Matching::NONE,
        };
        Ok(Key {
            renamed: renamed.to_vec(),
            standing: standing.to_vec(),
            asked: key,
            renaming: renaming.to_vec(),
        })
    }

    /// Whether a member is a `type` of the block in work: one of those
    /// being declared.
    #[waits]
    pub(super) fn being_declared(self, global: Global) -> Result<bool, Wrong> {
        Ok(global.source == Source::Work
            && matches!(
                self.reader.declaration_whole(global).await?,
                Some((Declaration::Former { .. }, _))
            ))
    }

    /// Whether a member names a `type` being declared: it is one, or a
    /// definition of the block in work whose type or body mentions one,
    /// itself or through the definitions of the block it mentions.
    #[waits]
    fn names_declared(self, global: Global) -> Result<bool, Wrong> {
        if self.being_declared(global).await? {
            return Ok(true);
        }
        if global.source != Source::Work {
            return Ok(false);
        }
        let mut seen = FrozenArray::of(self, &[global.member]);
        let mut next = 0;
        while next < seen.len() {
            let member = seen.read()[next];
            next += 1;
            let at = Global {
                source: Source::Work,
                member,
            };
            let Some((Declaration::Definition { type_, body }, source)) =
                self.reader.declaration_whole(at).await?
            else {
                continue;
            };
            let named = FrozenArray::of(
                self,
                &members_mentioned(self.world.source(source), &[type_, body]),
            );
            for &named in named.read() {
                let named_global = Global {
                    source: Source::Work,
                    member: named,
                };
                if self.being_declared(named_global).await? {
                    return Ok(true);
                }
                if !seen.read().contains(&named) {
                    seen = seen.push(self, named);
                }
            }
        }
        Ok(false)
    }

    /// Whether a value names a `type` being declared, or a variable that
    /// stands for a type that holds one.
    #[waits]
    pub(super) fn mentions_declared(self, value: Value) -> Result<bool, Wrong> {
        let (_, seen) = self
            .visit(
                value,
                Visitor::Declared {
                    found: false,
                    met: FrozenArray::new(),
                },
            )
            .await?;
        let Visitor::Declared { found, met } = seen else {
            return Ok(seen.found());
        };
        if found {
            return Ok(true);
        }
        for &member in met.read() {
            let global = Global {
                source: Source::Work,
                member,
            };
            if self.names_declared(global).await? {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

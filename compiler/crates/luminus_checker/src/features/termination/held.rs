//! What may not end, followed through a record (`language/syntax.md`,
//! Termination, In a record).
//!
//! **What a definition states.** Where its value, or the result of the
//! function it is, holds what may not end (`luminus_terms::Holds`): at a
//! path of fields, everything below it, or what another definition holds
//! below a path of its own. So the paths a definition holds are a
//! regular set, written as a grammar whose words are fields, as the
//! access graphs of Khedker, Sanyal and Karkare ("Heap reference analysis
//! using access graphs", TOPLAS 2007) write the unbounded paths a heap is
//! reached by. It may not end where its whole value is held (`below`).
//!
//! **What a value holds** (`Held`), beside what its term reached: places,
//! each what a definition holds below a path of its own, under a path of
//! the value's fields, of the definition's value or, where not
//! `applied`, of the result of the function it is. A mention of a
//! definition that holds something gives one place; a call gives what
//! the function's result holds; a projection narrows each place, or
//! drops it where no stated path passes the field; a constructor or a
//! tuple puts what each field holds under it; a `match` and a sequence
//! hold what each of their ends holds; a binding gives its name what the
//! value holds under its fields (in the context), and a mention of the
//! name holds that. An argument of a type former, or of a constructor's
//! parameter, holds nothing where it stands.
//!
//! **Taken.** A part whose rule does not pass on what it holds takes it
//! where it stands (`taken`): a mention of all it holds, so what reaches
//! it may not end, and where code has to end it is refused (LUS5003).
//! What the value of a definition holds is what the definition holds: the
//! member reads it against the places it states (`termination/`).
//! Where code has to end, a field of the record taken declared of a
//! function type that runs and takes or gives a value used once is never
//! called, and what is held through it counts for nothing there
//! (`Here::standing_where_ends`). A value is used once where its binder
//! is marked so or its type, as written, is a `type` declared `linear` or
//! `tracked`; a class read off any other type is not, which only refuses
//! more. A part taken inside code that has to end, but not where its
//! rule judges the position, counts every field.
//!
//! Time: O(1) to join two; a projection, a call or a build is O(the
//! places). A question of what a definition holds below a path reads the
//! places of the definitions it reaches once for each suffix of the
//! path, O(places × path). Space: one leaf for each place, one node for
//! each join.

use luminus_rules::Refusal;
use luminus_structures::{Handle, Set};
use luminus_terms::{Block, Class, Declaration, Form, Kind, Kinded, Read, Target, Term};

use crate::World;
use crate::features::Here;
use crate::features::termination::Reached;
use crate::values::{Global, Node, Source, Value};
use crate::waiting::{RunFromPlain, Work};
use crate::world::Typed;

/// What a value holds that may not end: nothing, or a node.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Held(pub(crate) Option<Handle<HeldNode>>);

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum HeldNode {
    Place(Place),
    Both(Held, Held),
}

/// What `global` holds below `path`, of its value or, where not
/// `applied`, of the result of the function it is; under the fields
/// `at` of the value that holds it.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Place {
    pub(crate) at: Box<[u32]>,
    pub(crate) global: Global,
    pub(crate) path: Box<[u32]>,
    pub(crate) applied: bool,
}

/// What a definition holds below a path.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) enum Below {
    Nothing,
    /// Something strictly below it, and not all of it.
    Under,
    /// All of it: a prefix of the path holds what may not end.
    Whole,
}

impl World<'_> {
    fn held_place(&self, place: Place) -> Held {
        Held(Some(self.held.intern(HeldNode::Place(place))))
    }

    /// What two values hold, one or the other.
    pub(crate) fn held_both(&self, first: Held, second: Held) -> Held {
        match (first.0, second.0) {
            (None, _) => second,
            (_, None) => first,
            (Some(_), Some(_)) => Held(Some(self.held.intern(HeldNode::Both(first, second)))),
        }
    }

    /// The places `held` names. A loop over a stack of nodes.
    pub(crate) fn places(&self, held: Held) -> Vec<Place> {
        let mut places = Vec::new();
        let mut stack = vec![held];
        while let Some(at) = stack.pop() {
            let Some(id) = at.0 else { continue };
            match self.held.get(id) {
                HeldNode::Place(place) => places.push(place.clone()),
                HeldNode::Both(first, second) => {
                    stack.push(*second);
                    stack.push(*first);
                }
            }
        }
        places
    }

    fn held_from(&self, places: Vec<Place>) -> Held {
        places.into_iter().fold(Held::default(), |held, place| {
            self.held_both(held, self.held_place(place))
        })
    }

    /// The member a target of the block `source` names.
    pub(crate) fn resolved(&self, source: Source, target: Target) -> Global {
        match target {
            Target::Own(member) => Global { source, member },
            Target::Imported(import) => {
                let (block, member) = self.source(source).imported(import);
                Global {
                    source: self.store.source(block),
                    member,
                }
            }
        }
    }

    /// What `global` holds below `path`, following each place through
    /// the definition it names. A path that grows names a definition
    /// whose cycle was whole before; one that does not is read as holding
    /// all, which only refuses. One loop over the questions still to
    /// read, each a definition, a path and whether only something at all
    /// is asked; a question met again adds nothing.
    pub(crate) fn below(&self, global: Global, path: &[u32]) -> Below {
        let mut found = Below::Nothing;
        let mut seen: Set<(Global, Box<[u32]>, bool)> = Set::default();
        let mut questions: Vec<(Global, Box<[u32]>, bool)> = vec![(global, path.into(), false)];
        while let Some((global, path, any)) = questions.pop() {
            if !seen.insert((global, path.clone(), any)) {
                continue;
            }
            let block = self.source(global.source);
            let Some(termination) = block.termination(global.member) else {
                continue;
            };
            for place in &termination.holds {
                let shared = place.at.len().min(path.len());
                if place.at[..shared] != path[..shared] {
                    continue;
                }
                let covers = place.at.len() <= path.len();
                match &place.through {
                    None if covers && !any => return Below::Whole,
                    None => found = found.max(Below::Under),
                    Some((target, from)) => {
                        let next = self.resolved(global.source, *target);
                        if !from.is_empty() && covers && next.source == global.source {
                            let earlier = block
                                .termination(next.member)
                                .map(|termination| termination.closed);
                            if earlier.is_none_or(|earlier| earlier >= termination.closed) {
                                if any {
                                    found = found.max(Below::Under);
                                    continue;
                                }
                                return Below::Whole;
                            }
                        }
                        match covers {
                            true => {
                                let mut asked = from.to_vec();
                                asked.extend_from_slice(&path[place.at.len()..]);
                                questions.push((next, asked.into(), any));
                            }
                            false => questions.push((next, from.clone(), true)),
                        }
                    }
                }
            }
        }
        found
    }

    /// Whether a place holds anything.
    pub(crate) fn place_holds(&self, place: &Place) -> bool {
        self.below(place.global, &place.path) != Below::Nothing
    }

    /// What taking `held` where it stands reaches: a mention of all it
    /// holds.
    pub(crate) fn taken(&self, held: Held) -> Reached {
        match self
            .places(held)
            .iter()
            .any(|place| self.place_holds(place))
        {
            true => self.reached_may_not_end(),
            false => Reached::default(),
        }
    }

    /// What a mention of `global`, a definition that holds something
    /// below its whole value, holds; `function` says it is a function,
    /// whose places are of its result.
    pub(crate) fn mention_held(&self, global: Global, function: bool) -> Held {
        let place = Place {
            at: Box::default(),
            global,
            path: Box::default(),
            applied: !function,
        };
        match self.place_holds(&place) {
            true => self.held_place(place),
            false => Held::default(),
        }
    }

    /// What a call of a part that holds `held` gives, and what it takes:
    /// a function whose whole result holds what may not end, or a call
    /// through a field that holds what may not end, does not end, and the
    /// call is a mention of it.
    pub(crate) fn called_held(&self, held: Held) -> (Held, Reached) {
        let places = self.places(held);
        let ends = places
            .iter()
            .all(|place| !place.applied && self.below(place.global, &place.path) != Below::Whole);
        if !ends {
            return (Held::default(), self.taken(held));
        }
        let applied = places
            .into_iter()
            .map(|place| Place {
                applied: true,
                ..place
            })
            .collect();
        (self.held_from(applied), Reached::default())
    }

    /// What the field `field` of a part that holds `held` holds, and
    /// what it takes: a field of a function is a mention of it.
    pub(crate) fn field_held(&self, held: Held, field: u32) -> (Held, Reached) {
        let mut under = Vec::new();
        let mut whole = Vec::new();
        for mut place in self.places(held) {
            match place.at.split_first() {
                Some((&first, rest)) if first == field => {
                    place.at = rest.into();
                    under.push(place);
                }
                Some(_) => {}
                None if !place.applied => whole.push(place),
                None => {
                    let mut path = place.path.to_vec();
                    path.push(field);
                    place.path = path.into();
                    if self.place_holds(&place) {
                        under.push(place);
                    }
                }
            }
        }
        (self.held_from(under), self.taken(self.held_from(whole)))
    }

    /// What a value built of `fields` holds: what each field holds, under
    /// it.
    pub(crate) fn built_held(&self, fields: impl IntoIterator<Item = (u32, Held)>) -> Held {
        let mut places = Vec::new();
        for (field, held) in fields {
            for mut place in self.places(held) {
                let mut at = vec![field];
                at.extend_from_slice(&place.at);
                place.at = at.into();
                places.push(place);
            }
        }
        self.held_from(places)
    }

    /// What a binding gives its name of what its value holds, and what
    /// the binding takes: what the value is whole, a function whose
    /// result holds what may not end or a value that does not end, is a
    /// mention where the binding stands.
    pub(crate) fn bound_held(&self, held: Held) -> (Held, Reached) {
        let (mut whole, mut under) = (Vec::new(), Vec::new());
        for place in self.places(held) {
            let is_whole = place.at.is_empty()
                && (!place.applied || self.below(place.global, &place.path) == Below::Whole);
            match is_whole {
                true => whole.push(place),
                false => under.push(place),
            }
        }
        (self.held_from(under), self.taken(self.held_from(whole)))
    }
}

impl Here<'_, '_> {
    /// What `typed`, of the type `type_`, reached where code has to end,
    /// with what it holds taken there: a field of the record it is
    /// declared of a function type that runs and takes or gives a value
    /// used once is never called there, and what a place holds through
    /// it counts for nothing.
    pub(crate) fn standing_where_ends(
        self,
        work: &mut Work<'_>,
        typed: Typed,
        type_: Value,
    ) -> Result<Reached, Refusal> {
        let world = self.world;
        let answer = world.answer(typed).ends;
        let places = world.places(answer.held);
        if places.is_empty() {
            return Ok(answer.reached);
        }
        let never = self.never_called(work, type_)?;
        let counts = places.iter().any(|place| match (&never, place.at.first()) {
            (Some((_, never)), Some(first)) if never.contains(first) => false,
            (Some((count, never)), None) => match world.below(place.global, &place.path) {
                Below::Nothing => false,
                Below::Whole => true,
                Below::Under => (0..*count)
                    .filter(|field| !never.contains(field))
                    .any(|field| {
                        let mut path = place.path.to_vec();
                        path.push(field);
                        world.below(place.global, &path) != Below::Nothing
                    }),
            },
            _ => world.place_holds(place),
        });
        Ok(match counts {
            true => world.reached_both(answer.reached, world.reached_may_not_end()),
            false => answer.reached,
        })
    }

    /// The count of the fields of the record or tuple `type_` is, and
    /// those declared of a function type that runs and takes or gives a
    /// value used once. A field is read as the constructor declares it,
    /// so one of a parameter type is no such field; a value is used once
    /// where its binder is marked so or its type, as written, is a
    /// `type` declared `linear` or `tracked`. None for another type.
    fn never_called(
        self,
        work: &mut Work<'_>,
        type_: Value,
    ) -> Result<Option<(u32, Vec<u32>)>, Refusal> {
        let world = self.world;
        let head = self
            .reader()
            .read_type(type_)
            .driven(work)
            .map_err(|wrong| self.refuse(wrong))?;
        let (source, binders, skip) = match world.store.node(head) {
            Node::TupleType(closure) => match world.source(closure.source).form(closure.term) {
                Form::TupleType { binders } => (closure.source, binders, 0),
                _ => return Ok(None),
            },
            Node::Rigid { global, .. } => {
                let block = world.source(global.source);
                let (Some(Declaration::Former { parameters, .. }), [constructor]) = (
                    block.declaration(global.member),
                    block.constructors(global.member),
                ) else {
                    return Ok(None);
                };
                let Some(declaration) = block.declaration(*constructor) else {
                    return Ok(None);
                };
                match block.form(declaration.type_()) {
                    Form::FunctionType { binders, .. } => {
                        (global.source, binders, parameters as usize)
                    }
                    _ => return Ok(Some((0, Vec::new()))),
                }
            }
            _ => return Ok(None),
        };
        let block = world.source(source);
        let count = binders.len().saturating_sub(skip);
        let never = (0..count)
            .filter(|&field| {
                takes_or_gives_used_once(world, source, block, binders.get(skip + field).type_)
            })
            .map(|field| field as u32)
            .collect();
        Ok(Some((count as u32, never)))
    }
}

/// Whether `term`, written in the block `source`, is a function type that
/// runs and takes or gives a value used once.
fn takes_or_gives_used_once(world: &World<'_>, source: Source, block: &Block, term: Term) -> bool {
    let Form::FunctionType {
        kind: Kinded::Is(Kind::Runs),
        binders,
        result,
    } = block.form(term)
    else {
        return false;
    };
    let used_once = |term: Term| {
        let former = match block.form(term) {
            Form::Mention(target, _) => target,
            Form::Application { function, .. } => match block.form(function) {
                Form::Mention(target, _) => target,
                _ => return false,
            },
            _ => return false,
        };
        let global = world.resolved(source, former);
        let declared = world.source(global.source);
        let Some(Declaration::Former { type_, .. }) = declared.declaration(global.member) else {
            return false;
        };
        let sort = match declared.form(type_) {
            Form::FunctionType { result, .. } => declared.form(result),
            form => form,
        };
        matches!(sort, Form::Sort(Some(Class::Linear | Class::Tracked), _))
    };
    (0..binders.len()).any(|index| {
        let binder = binders.get(index);
        matches!(binder.mark, Some(Class::Linear | Class::Tracked)) || used_once(binder.type_)
    }) || used_once(result)
}

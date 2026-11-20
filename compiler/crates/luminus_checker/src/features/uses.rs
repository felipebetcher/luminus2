//! The count of uses (`language/theory.md`, Classes, Where marks are
//! written, rule 1 of Rules; `language/syntax.md`, Inductive types,
//! Functions, Blocks; `language/memory.md`, Records).
//!
//! **What an answer carries** (`Uses`), beside its type: what the term
//! used, a count for each path, as if it stood where a use counts once;
//! and what flows out of it, the paths its value is (a variable, a field
//! of one, what a block or each branch ends in), each with where it was
//! written. A path is a variable, by its level, and the fields taken of
//! it: a use of `v` alone is a use of each of its fields.
//!
//! **A count** is one use, many, or a disagreement of two branches
//! (`Times`), with the first two places used and the first place of each
//! kind of position that a class may refuse: where the path flowed into
//! a binder held `free`, where a value of the program runs, where a
//! value must exist. Counts add (one and one is many, a disagreement
//! stays one) and branches join path by path (equal counts stay, others
//! disagree, a path one branch leaves is a disagreement). A path that
//! flows out of one branch alone counts once there; a record one branch
//! uses whole and another field by field, each once, is one use. A
//! branch whose end is never reached joins as nothing (`diverges`): one
//! no value reaches, one that binds a value of a type none of which can
//! be built (rule 5 of Rules), and a call that gives one.
//!
//! **Where a term stands** (`Standing`) is part of its question: where
//! its code runs, where it is tracked (the body of a tracked function,
//! whose binders hold as the fields of a value held `tracked`), or where
//! nothing is counted (a type, an argument for a binder marked `ghost`
//! or of an erased function, a `ghost` or `constant` binding, the body
//! of an erased function, the value of a definition the checker
//! computes). A binder closed in a body reads it, so it cannot be the
//! rule's that places the body. A term asked where nothing is counted
//! answers nothing.
//!
//! **Placing a part** is its rule's (`answers.rs`): it adds the part's
//! uses, and counts what flows out of it by where it stands (`Place`,
//! read off `Stands`): at a binder, by
//! how the binder holds a value of its type (`Hold`), nothing where it
//! holds it `ghost`; as the result of a function, once; as the function
//! of a call or a value taken apart, once. What a call gives flows
//! nothing: its arguments were counted at its binders. The fields of a
//! value built (a tuple, a constructor applied) flow out with how the
//! value holds each (`Flow::slot`), and count where the value is placed
//! as that place holds its fields; a field of the tuple a function ends
//! in counts once. A field read of a value built there flows on where
//! its slot holds it once, and counts as its slot holds it otherwise; any
//! other field held once is left with a value no name holds (`PartLeft`).
//! A mention or a call of an erased function flows too, and where a value
//! must exist it is LUS4002.
//!
//! **A binder closes** where it is bound (`close`): a function's by the
//! function, a binding's by the sequence, a branch's fields by the
//! branch, a statement that takes a value apart by the end of the
//! sequence, its rest the branch of its constructor. Its hold is read
//! off the class of its type (a question of `properties`), its mark and
//! where it stands; a path below it is held by the table of taking a
//! value apart, field by field. A `free` path takes any count, a
//! `linear` or `tracked` one exactly one, and no `ghost` one stands
//! where a value must exist (LUS4001). A path used once that flows into
//! a binder held `free` is copied, and a token stands nowhere a value of
//! the program runs. A path used once that no use reaches is never
//! used, unless the end is never reached, but the binder that ended the
//! path, which holds a value none of which can be built; a record used field by field
//! is read for the fields it holds once. The fields a pattern opens of a
//! path are that path's fields (`Alias`); in the branch of a `match` on
//! a path, the fields below it are the branch's fields, and the
//! scrutinee given back to a default branch is used where the branch
//! uses it. What flows out of a scope from a binder of it counts once
//! there, and flows on as its binder held it (`Flowing::Closed`): one
//! held `linear` placed where it is copied, or held `tracked` where a
//! value runs, is refused as that binder would be.
//!
//! **Captures.** What a function that runs, written inside another, uses
//! of the variables around it stands where a value runs: a variable held
//! otherwise than `ghost` is LUS4004. The function of a join point is
//! code of the one around, and reads all but what is used once, which is
//! LUS4004 too. Every variable around a tracked lambda is erased there.
//! An answer carries the variables it mentions outside a type, erased or
//! not (`UsesNode::mentions`); a function written inside another, of any
//! kind, captures none whose type `Capturable` does not hold of (LUS4028),
//! but an erased one whose result is objective.
//!
//! **What a `match` looks at** (rule 5 of Rules, `matches::looks_at`):
//! one that runs on a value out of the program that is no constant, where
//! more than one constructor that can be built fits, is refused where its
//! branches use a value held once (LUS4003), and otherwise flows out as
//! `Flowing::LooksAtNothing`, refused wherever something keeps it.
//!
//! **A local with an address** (`language/memory.md`) is written out in
//! the finished term: where it is bound, a call of `cell` opened into the
//! address, its whole access and the mark of the cell (a `Frame`), then
//! the write of the value; a read by name and a write are calls on the
//! access; and on each path out of its scope, `end_cell` takes the
//! access, empty, and the mark. So the count above is the count of a
//! cell: the access and the mark are tokens, used once on each path, a
//! loop carries the access as any local, and what each call asks of the
//! content is its type. What is left is that the mark never leaves the
//! frame: a use counts where it was taken (`Count::misplaced`), but at
//! the binder of a `Frame` of the member stated `EndCell`
//! (`Place::EndsCell`), and the names a statement opens are the fields
//! of what it opens; a path held once whose type holds a mark (the
//! property `Frame`), taken anywhere else, flowing out of its scope
//! included, is LUS4031 where its binder closes.
//!
//! Not here: which calls are no term and which bindings are opaque (the
//! feature of actions, rule 6 of Rules), so a call that makes a new value
//! does not yet make a `match` around it run.
//!
//! Time: adding a part's uses is O(its paths × log the paths of the
//! rule), placing O(its flows); a binder closes in O(the paths of its
//! scope) and, for the paths below it, O(their fields) class questions
//! and, for each path held once taken out of place, one question of the
//! property `Frame`, each kept by the engine. Space: one interned node for each answer
//! that uses something, one for each path.

use std::collections::BTreeMap;

use luminus_rules::{Refusal, ask, rule};
use luminus_structures::Id;
use luminus_terms::{Class, Form, Judgment, Kind, Known, Read, Term};

use crate::World;
use crate::evaluate::Budget;
use crate::features::Here;
use crate::features::answers::{Body, Builds, Event, Holding, Role, Stands};
use crate::features::matches::{TakenApart, branch_binders, looks_at, scrutinee_hold};
use crate::features::properties::class::{Answer, TypeClass};
use crate::features::properties::judgments::{Judged, judgment_goal};
use crate::features::properties::{
    Matching, Property, PropertyAsked, Sought, Standing as Standings, binders_of,
};
use crate::features::tuples::record_binders;
use crate::values::{Instance, Node, Source, Value};
use crate::world::{Asked, Context, Typed, Wrong};

/// Where a term stands: where its code runs, where it is tracked (the
/// body of a tracked function, whose binders are held as the fields of
/// a value held `tracked`), or where nothing is counted.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Standing {
    Runs,
    Tracked,
    Erased,
}

/// How a binder holds a value (`language/theory.md`, Classes).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Hold {
    Free,
    Linear,
    Tracked,
    Ghost,
}

impl Hold {
    /// How a binder of a type of `class`, written with `mark`, holds a
    /// value where it stands. A class not known counts as used once and
    /// in the program.
    pub(crate) fn of(class: TypeClass, mark: Option<Class>, standing: Standing) -> Hold {
        let class = class.marked(mark);
        let own = match (class.proposition, class.in_program, class.used_once) {
            (true, ..) => Hold::Ghost,
            (false, Answer::No, Answer::No) => Hold::Ghost,
            (false, Answer::No, _) => Hold::Tracked,
            (false, _, Answer::No) => Hold::Free,
            (false, ..) => Hold::Linear,
        };
        match standing {
            Standing::Runs => own,
            Standing::Tracked => Hold::Tracked.field(own),
            Standing::Erased => Hold::Ghost,
        }
    }

    /// How a field held `own` by its class is held in a value held so
    /// (`language/syntax.md`, Inductive types, the table).
    pub(crate) fn field(self, own: Hold) -> Hold {
        match (self, own) {
            (Hold::Ghost, _) => Hold::Ghost,
            (Hold::Tracked, Hold::Free | Hold::Ghost) => Hold::Ghost,
            (Hold::Tracked, _) => Hold::Tracked,
            (Hold::Free | Hold::Linear, own) => own,
        }
    }

    fn once(self) -> bool {
        matches!(self, Hold::Linear | Hold::Tracked)
    }
}

/// A variable, by its level, and the fields taken of it.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Path(Id<PathNode>);

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct PathNode {
    pub(crate) level: u32,
    pub(crate) fields: Box<[u32]>,
}

/// How often a path was used.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Times {
    One,
    Many,
    /// Two branches used it differently.
    Disagree,
}

/// What a path was used: how often, where first and second, and the
/// first place of each position a class may refuse.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Count {
    times: Times,
    first: Term,
    second: Option<Term>,
    /// Where it flowed into a binder held `free`.
    copied: Option<Term>,
    /// Where it stood where a value of the program runs.
    runs: Option<Term>,
    /// Where it stood where a value must exist.
    valued: Option<Term>,
    /// Where it was taken other than at the binder of a `Frame` of the
    /// end of a cell: a value that holds a mark may be taken nowhere
    /// else (LUS4031).
    misplaced: Option<Term>,
}

impl Count {
    fn once(site: Term) -> Count {
        Count {
            times: Times::One,
            first: site,
            second: None,
            copied: None,
            runs: None,
            valued: None,
            misplaced: Some(site),
        }
    }

    /// Two uses, `self` first.
    fn sum(self, other: Count) -> Count {
        Count {
            times: match (self.times, other.times) {
                (Times::Disagree, _) | (_, Times::Disagree) => Times::Disagree,
                _ => Times::Many,
            },
            first: self.first,
            second: self.second.or(Some(other.first)),
            copied: self.copied.or(other.copied),
            runs: self.runs.or(other.runs),
            valued: self.valued.or(other.valued),
            misplaced: self.misplaced.or(other.misplaced),
        }
    }

    /// What two branches used.
    fn join(self, other: Count) -> Count {
        Count {
            times: match self.times == other.times {
                true => self.times,
                false => Times::Disagree,
            },
            ..self.sum(other)
        }
    }

    /// A use counted already, placed where `place` says.
    fn placed(self, place: Count) -> Count {
        Count {
            copied: self.copied.or(place.copied),
            runs: self.runs.or(place.runs),
            valued: self.valued.or(place.valued),
            ..self
        }
    }

    /// What a branch used that another did not.
    fn alone(self) -> Count {
        Count {
            times: Times::Disagree,
            ..self
        }
    }
}

/// What flows out of a term.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Flow {
    what: Flowing,
    site: Term,
    /// How the value built around it holds it, where it is a field of
    /// one, which field, and whether that value is a tuple.
    slot: Option<Hold>,
    field: u32,
    tuple: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Flowing {
    Path(Path),
    /// A path that flowed out of one branch alone, counted once there:
    /// where it is placed, what the place asks of a value is asked of
    /// it, and it is used no more.
    Counted(Path),
    /// A mention or a call of an erased function.
    ErasedFunction,
    /// The value of a path of a binder whose scope it flowed out of,
    /// held so there: it counted once in its scope, and is held as its
    /// binder held it where it is placed.
    Closed {
        path: Path,
        hold: Hold,
    },
    /// A `match` that runs on a value out of the program, where several
    /// constructors fit, whose branches run nothing: it stands only
    /// where nothing keeps its value (rule 5 of Rules).
    LooksAtNothing,
}

/// What a term used and what flows out of it: nothing, or a node.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Uses(Option<Id<UsesNode>>);

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct UsesNode {
    counts: Box<[(Path, Count)]>,
    flows: Box<[Flow]>,
    /// The end of the term is never reached.
    diverges: bool,
    /// The variables it mentions outside a type, erased or not, each by
    /// its level with where it is first mentioned, sorted: what a
    /// function written around it captures (LUS4028).
    mentions: Box<[(u32, Term)]>,
}

/// Where a part stands, which counts what flows out of it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Place {
    /// At a binder that holds it so; at one held `ghost`, nothing is
    /// counted.
    Binder(Hold),
    /// The result of a function, held so.
    Result(Hold),
    /// The function of a call, or a value taken apart.
    Once,
    /// The binder of a `Frame` of the member stated `EndCell`, held so:
    /// the one place a value that holds the mark of a cell is taken
    /// besides the statement that opens it.
    EndsCell(Hold),
}

/// The fields a name stands for: the uses of the variable of `level`
/// are uses of `path`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Alias {
    pub(crate) level: u32,
    pub(crate) path: Path,
}

/// A binder to close: its level, how it holds its value, its type, read
/// in `context`, where it is written, which a fault names where no use
/// stands, and whether it ends the path it is bound on: it holds a value
/// of a type none of which can be built, and the path had not ended.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Binder {
    pub(crate) level: u32,
    pub(crate) hold: Hold,
    pub(crate) type_: Value,
    pub(crate) context: Context,
    pub(crate) site: Term,
    pub(crate) ends: bool,
}

impl World<'_> {
    pub(crate) fn use_path(&self, level: u32, fields: &[u32]) -> Path {
        Path(self.paths.intern(PathNode {
            level,
            fields: fields.into(),
        }))
    }

    pub(crate) fn path_node(&self, path: Path) -> &PathNode {
        self.paths.get(path.0)
    }

    fn uses_node(&self, uses: Uses) -> Option<&UsesNode> {
        uses.0.map(|id| self.uses.get(id))
    }

    /// Each variable a term used or whose value flows out of it, by its
    /// level, with where it was first written: what a part the checker
    /// computes mentions (`constants.rs`).
    pub(crate) fn used_variables(&self, uses: Uses) -> Vec<(u32, Term)> {
        let Some(node) = self.uses_node(uses) else {
            return Vec::new();
        };
        let counted = node
            .counts
            .iter()
            .map(|(path, count)| (self.path_node(*path).level, count.first));
        let flowing = node.flows.iter().filter_map(|flow| match &flow.what {
            Flowing::Path(path) | Flowing::Counted(path) => {
                Some((self.path_node(*path).level, flow.site))
            }
            _ => None,
        });
        counted.chain(flowing).collect()
    }

    /// What flows out of a variable of `level`, written at `site`, where
    /// something is counted, and its mention.
    pub(crate) fn variable_uses(&self, level: u32, site: Term, counted: bool) -> Uses {
        let path = self.use_path(level, &[]);
        let flows: Box<[Flow]> = match counted {
            true => Box::new([Flow {
                what: Flowing::Path(path),
                site,
                slot: None,
                field: 0,
                tuple: false,
            }]),
            false => Box::default(),
        };
        Uses(Some(self.uses.intern(UsesNode {
            counts: Box::default(),
            flows,
            diverges: false,
            mentions: Box::new([(level, site)]),
        })))
    }

    /// What flows out of a mention or a call of an erased function.
    pub(crate) fn erased_function_uses(&self, site: Term) -> Uses {
        self.flowing(Flow {
            what: Flowing::ErasedFunction,
            site,
            slot: None,
            field: 0,
            tuple: false,
        })
    }

    /// What flows out of a `match` at `site` that looks at nothing.
    pub(crate) fn looks_at_nothing(&self, site: Term) -> Uses {
        self.flowing(Flow {
            what: Flowing::LooksAtNothing,
            site,
            slot: None,
            field: 0,
            tuple: false,
        })
    }

    fn flowing(&self, flow: Flow) -> Uses {
        Uses(Some(self.uses.intern(UsesNode {
            counts: Box::default(),
            flows: Box::new([flow]),
            diverges: false,
            mentions: Box::default(),
        })))
    }

    /// What flows out of `typed`.
    pub(crate) fn flows(&self, typed: Typed) -> Vec<Flow> {
        self.uses_node(self.answer(typed).uses)
            .map_or_else(Vec::new, |node| node.flows.to_vec())
    }

    /// The variables `uses` mentions, each by its level with where it is
    /// first mentioned.
    pub(crate) fn mentions(&self, uses: Uses) -> Vec<(u32, Term)> {
        self.uses_node(uses)
            .map_or_else(Vec::new, |node| node.mentions.to_vec())
    }

    /// The one path that flows out of `typed`, where exactly one does.
    pub(crate) fn flowing_path(&self, typed: Typed) -> Option<Path> {
        match self.flows(typed).as_slice() {
            [
                Flow {
                    what: Flowing::Path(path),
                    ..
                },
            ] => Some(*path),
            _ => None,
        }
    }

    /// The path `path` with `fields` after it.
    pub(crate) fn path_below(&self, path: Path, fields: &[u32]) -> Path {
        let node = self.path_node(path);
        let mut all = node.fields.to_vec();
        all.extend_from_slice(fields);
        self.use_path(node.level, &all)
    }
}

/// What the parts of a rule used, as a rule adds and places them.
#[derive(Clone, Default, Debug)]
pub(crate) struct Counting {
    counts: BTreeMap<Path, Count>,
    flows: Vec<Flow>,
    diverges: bool,
    mentions: BTreeMap<u32, Term>,
}

impl Counting {
    /// Adds what `typed` used, and gives back what flows out of it.
    pub(crate) fn add(&mut self, world: &World<'_>, typed: Typed) -> Vec<Flow> {
        self.add_uses(world, world.answer(typed).uses)
    }

    /// Adds what `uses` used, and gives back what flows out of it.
    pub(crate) fn add_uses(&mut self, world: &World<'_>, uses: Uses) -> Vec<Flow> {
        let Some(node) = world.uses_node(uses) else {
            return Vec::new();
        };
        for &(path, count) in &node.counts {
            self.count(path, count);
        }
        for &(level, site) in &node.mentions {
            self.mentions.entry(level).or_insert(site);
        }
        self.diverges |= node.diverges;
        node.flows.to_vec()
    }

    /// Adds what `typed` used, and what flows out of it flows out of the
    /// rule too.
    pub(crate) fn pass(&mut self, world: &World<'_>, typed: Typed) {
        let flows = self.add(world, typed);
        self.flow(flows);
    }

    /// What flows out of the rule.
    pub(crate) fn flow(&mut self, flows: Vec<Flow>) {
        for flow in flows {
            if !self.flows.iter().any(|kept| kept.what == flow.what) {
                self.flows.push(flow);
            }
        }
    }

    /// The rule never ends.
    pub(crate) fn diverge(&mut self) {
        self.diverges = true;
    }

    fn count(&mut self, path: Path, count: Count) {
        self.counts
            .entry(path)
            .and_modify(|kept| *kept = kept.sum(count))
            .or_insert(count);
    }

    /// Counts `flows` where they stand.
    pub(crate) fn place(
        &mut self,
        here: Here<'_, '_>,
        flows: Vec<Flow>,
        place: Place,
    ) -> Result<(), Refusal> {
        for flow in flows {
            // A field of a value built is held as the value holds its
            // fields, but a field of the tuple a function ends in, which
            // counts once.
            let place = match (place, flow.slot) {
                (Place::Binder(hold), Some(slot)) => Place::Binder(hold.field(slot)),
                (Place::Result(hold), Some(slot)) if flow.tuple => match hold.field(slot) {
                    Hold::Ghost => Place::Binder(Hold::Ghost),
                    _ => Place::Result(hold),
                },
                (Place::Result(hold), Some(slot)) => Place::Binder(hold.field(slot)),
                (Place::Result(Hold::Ghost), None) => Place::Binder(Hold::Ghost),
                (place, _) => place,
            };
            let site = flow.site;
            let (place, misplaced) = match place {
                Place::EndsCell(hold) => (Place::Binder(hold), None),
                place => (place, Some(site)),
            };
            let count = match place {
                Place::Binder(Hold::Ghost) => continue,
                Place::Binder(Hold::Free) => Count {
                    times: Times::Many,
                    copied: Some(site),
                    runs: Some(site),
                    valued: Some(site),
                    ..Count::once(site)
                },
                Place::Binder(Hold::Linear) => Count {
                    runs: Some(site),
                    valued: Some(site),
                    ..Count::once(site)
                },
                Place::Binder(Hold::Tracked) | Place::Result(_) => Count {
                    valued: Some(site),
                    ..Count::once(site)
                },
                Place::Once | Place::EndsCell(_) => Count::once(site),
            };
            let count = Count { misplaced, ..count };
            match flow.what {
                Flowing::Path(path) => self.count(path, count),
                Flowing::Counted(path) => {
                    self.counts
                        .entry(path)
                        .and_modify(|kept| *kept = kept.placed(count))
                        .or_insert(count);
                }
                Flowing::ErasedFunction if count.valued.is_some() => {
                    return Err(here.world.fault(
                        Asked {
                            term: site,
                            ..here.asked
                        },
                        Wrong::ErasedRuns,
                    ));
                }
                Flowing::ErasedFunction => {}
                Flowing::Closed { path, hold } => {
                    let usage = match hold {
                        Hold::Linear if count.copied.is_some() => Some(Usage::Copied),
                        Hold::Tracked if count.runs.is_some() => Some(Usage::TokenWhereValueRuns),
                        _ => None,
                    };
                    if let Some(usage) = usage {
                        return Err(here.world.fault(
                            Asked {
                                term: site,
                                ..here.asked
                            },
                            Wrong::Usage {
                                usage,
                                path,
                                other: None,
                            },
                        ));
                    }
                }
                // Something keeps the value of a `match` that has
                // nothing to look at.
                Flowing::LooksAtNothing => {
                    return Err(here.world.fault(
                        Asked {
                            term: site,
                            ..here.asked
                        },
                        Wrong::NothingToLookAt,
                    ));
                }
            }
        }
        Ok(())
    }

    /// The flows of the field `field`, held `hold`, of a value built, a
    /// tuple where `tuple` says: they flow out with it.
    pub(crate) fn slotted(flows: Vec<Flow>, hold: Hold, tuple: bool, field: u32) -> Vec<Flow> {
        flows
            .into_iter()
            .map(|flow| Flow {
                slot: Some(flow.slot.map_or(hold, |slot| hold.field(slot))),
                field,
                tuple,
                ..flow
            })
            .collect()
    }

    /// Counts what flows out of a value whose field `field` is read
    /// (`language/memory.md`, Records), and gives back what flows out of
    /// the field. Of a variable, the path below it. Of a value built
    /// there, each other field is counted as its slot holds it, and one
    /// held once is left with a value no name holds (`PartLeft`); the
    /// field read flows on where it is held once, and is counted as its
    /// slot holds it otherwise.
    pub(crate) fn projected(
        &mut self,
        here: Here<'_, '_>,
        flows: Vec<Flow>,
        field: u32,
    ) -> Result<Vec<Flow>, Refusal> {
        let world = here.world;
        let mut out = Vec::new();
        for flow in flows {
            match (flow.what, flow.slot) {
                (Flowing::ErasedFunction | Flowing::Closed { .. }, None) => {}
                (Flowing::LooksAtNothing, None) => out.push(flow),
                (Flowing::Path(path), None) => out.push(Flow {
                    what: Flowing::Path(world.path_below(path, &[field])),
                    ..flow
                }),
                (Flowing::Counted(path), None) => out.push(Flow {
                    what: Flowing::Counted(world.path_below(path, &[field])),
                    ..flow
                }),
                (_, Some(slot)) if flow.field == field && slot.once() => out.push(Flow {
                    slot: None,
                    tuple: false,
                    ..flow
                }),
                (_, Some(slot)) if flow.field != field && slot.once() => {
                    return Err(world.fault(
                        Asked {
                            term: flow.site,
                            ..here.asked
                        },
                        Wrong::PartLeft,
                    ));
                }
                (_, Some(slot)) => {
                    let unslotted = Flow {
                        slot: None,
                        tuple: false,
                        ..flow
                    };
                    self.place(here, vec![unslotted], Place::Binder(slot))?;
                }
            }
        }
        Ok(out)
    }

    /// What two branches used: `other` after `self`.
    pub(crate) fn join(&mut self, world: &World<'_>, mut other: Counting) {
        // What either mentions is mentioned, whether its end is reached
        // or not.
        let mut mentions = std::mem::take(&mut self.mentions);
        for (level, site) in std::mem::take(&mut other.mentions) {
            mentions.entry(level).or_insert(site);
        }
        other.mentions.clone_from(&mentions);
        self.mentions = mentions;
        match (self.diverges, other.diverges) {
            (true, false) => {
                *self = other;
                return;
            }
            (false, true) => return,
            _ => {}
        }
        let mut other = other;
        // A path that flows out of one branch alone is used there, once.
        self.flows_alone(&other.flows);
        other.flows_alone(&self.flows);
        let mut theirs = other.counts;
        lift(world, &self.counts, &mut theirs);
        lift(world, &theirs, &mut self.counts);
        let mut joined = BTreeMap::new();
        for (path, count) in std::mem::take(&mut self.counts) {
            let count = match theirs.remove(&path) {
                Some(their) => count.join(their),
                None => count.alone(),
            };
            joined.insert(path, count);
        }
        for (path, count) in theirs {
            joined.insert(path, count.alone());
        }
        self.counts = joined;
        self.flow(other.flows);
    }

    /// Counts once each path that flows out of this branch and not out
    /// of the other, whose flows are `others`.
    fn flows_alone(&mut self, others: &[Flow]) {
        let alone: Vec<Flow> = self
            .flows
            .iter()
            .filter(|flow| {
                matches!(flow.what, Flowing::Path(_))
                    && !others.iter().any(|other| other.what == flow.what)
            })
            .copied()
            .collect();
        for flow in alone {
            if let Flowing::Path(path) = flow.what {
                self.count(path, Count::once(flow.site));
                for kept in &mut self.flows {
                    if kept.what == flow.what {
                        kept.what = Flowing::Counted(path);
                    }
                }
            }
        }
    }

    /// Gives the uses of each variable `aliases` names to the path it
    /// stands for.
    pub(crate) fn alias(&mut self, world: &World<'_>, aliases: &[Alias]) {
        if aliases.is_empty() {
            return;
        }
        let moved: Vec<(Path, Count)> = self
            .counts
            .iter()
            .filter(|(path, _)| {
                let level = world.path_node(**path).level;
                aliases.iter().any(|alias| alias.level == level)
            })
            .map(|(path, count)| (*path, *count))
            .collect();
        for (path, count) in moved {
            self.counts.remove(&path);
            let node = world.path_node(path);
            let alias = aliases
                .iter()
                .find(|alias| alias.level == node.level)
                .expect("an alias of the level");
            self.count(world.path_below(alias.path, &node.fields), count);
        }
        self.flows = std::mem::take(&mut self.flows)
            .into_iter()
            .map(|flow| match flow.what {
                Flowing::Path(path) | Flowing::Counted(path) => {
                    let node = world.path_node(path);
                    let Some(alias) = aliases.iter().find(|alias| alias.level == node.level) else {
                        return flow;
                    };
                    let path = world.path_below(alias.path, &node.fields);
                    Flow {
                        what: match flow.what {
                            Flowing::Counted(_) => Flowing::Counted(path),
                            _ => Flowing::Path(path),
                        },
                        ..flow
                    }
                }
                Flowing::ErasedFunction | Flowing::LooksAtNothing | Flowing::Closed { .. } => flow,
            })
            .collect();
    }

    /// In the branch of a `match` on `scrutinee` that binds `fields`, a
    /// path below the scrutinee is a path below the field it goes
    /// through, and the scrutinee whole is each field.
    pub(crate) fn through(&mut self, world: &World<'_>, scrutinee: Path, fields: &[u32]) {
        let root = world.path_node(scrutinee).clone();
        let moved: Vec<(Path, Count)> = self
            .counts
            .iter()
            .filter(|(path, _)| {
                let node = world.path_node(**path);
                node.level == root.level && node.fields.starts_with(&root.fields)
            })
            .map(|(path, count)| (*path, *count))
            .collect();
        for (path, count) in moved {
            self.counts.remove(&path);
            let node = world.path_node(path).clone();
            match node.fields.get(root.fields.len()) {
                Some(&field) => match fields.get(field as usize) {
                    Some(&level) => {
                        let rest = &node.fields[root.fields.len() + 1..];
                        self.count(world.use_path(level, rest), count);
                    }
                    None => self.count(path, count),
                },
                None => {
                    for &level in fields {
                        self.count(world.use_path(level, &[]), count);
                    }
                }
            }
        }
    }

    /// Whether a use of `path` itself was counted.
    pub(crate) fn uses_path(&self, path: Path) -> bool {
        self.counts.contains_key(&path)
    }

    /// What the rule mentions, with nothing counted: the answer of a
    /// part where nothing is counted. The variables of `depth` and above,
    /// bound inside it, are none of the scope's.
    pub(crate) fn mentioned(self, depth: u32) -> Counting {
        Counting {
            mentions: self
                .mentions
                .into_iter()
                .filter(|(level, _)| *level < depth)
                .collect(),
            ..Counting::default()
        }
    }

    /// The answer of what the rule used.
    pub(crate) fn uses(self, world: &World<'_>) -> Uses {
        if self.counts.is_empty()
            && self.flows.is_empty()
            && !self.diverges
            && self.mentions.is_empty()
        {
            return Uses::default();
        }
        Uses(Some(world.uses.intern(UsesNode {
            counts: self.counts.into_iter().collect(),
            flows: self.flows.into_boxed_slice(),
            diverges: self.diverges,
            mentions: self.mentions.into_iter().collect(),
        })))
    }
}

/// Whether the rule `here` asks is a call of the member stated
/// `EndCell`. O(1).
fn calls_end_of_cell(here: Here<'_, '_>) -> bool {
    let world = here.world;
    let Form::Application { function, .. } = world.block.form(here.asked.term) else {
        return false;
    };
    let Form::Mention(target, site) = world.block.form(function) else {
        return false;
    };
    let reader = here.reader();
    let (global, _) = reader.global(Source::Work, Instance::OWN, target, site);
    reader.known(global) == Some(Known::EndCell)
}

/// What a `match`, or a statement of a sequence, reads of the value it
/// takes apart: the path it is, where it is one, how it is held, and
/// what flows out of it.
#[derive(Clone, Debug)]
pub(crate) struct TakenUse {
    pub(crate) path: Option<Path>,
    pub(crate) hold: Hold,
    pub(crate) flows: Vec<Flow>,
}

/// The branches of a value a statement takes apart, whose rest is one
/// more branch: the statement, what the other branches used, the type
/// taken apart and how it is used.
#[derive(Clone, Debug)]
struct Pending {
    asked: Asked,
    others: Option<Counting>,
    taken: TakenApart,
    hold: Hold,
    path: Option<Path>,
}

/// What the parts of a rule used, as they are placed (`answers.rs`),
/// and what its scope owes where it closes.
#[derive(Clone, Default, Debug)]
pub(crate) struct Using {
    counting: Counting,
    /// The binders bound in the scope, which close where it does.
    binders: Vec<Binder>,
    /// The names a pattern opened of a path, which are its fields.
    aliases: Vec<Alias>,
    /// The value the rule takes apart, which its branches read.
    taken: Option<TakenUse>,
    /// The value taken apart that this is a branch of.
    branch_of: Option<TakenUse>,
    /// How the value a pattern opened, which is no path, is held.
    opened: Option<Hold>,
    pending: Option<Pending>,
    /// The body of the function the rule is.
    function: Option<Body>,
}

impl Using {
    /// What a branch of the rule starts from: the value taken apart.
    pub(crate) fn branch(&self) -> Using {
        Using {
            branch_of: self.taken.clone(),
            ..Using::default()
        }
    }

    /// What two branches used: `other` after `self`.
    pub(crate) fn join(mut self, world: &World<'_>, other: Using) -> Using {
        self.counting.join(world, other.counting);
        self
    }

    /// The binders `binders` bound: one that holds a value none of which
    /// can be built ends the path where it had not ended.
    fn binds(&mut self, binders: Vec<Binder>) {
        for mut binder in binders {
            if self.counting.diverges {
                binder.ends = false;
            } else if binder.ends {
                self.counting.diverge();
            }
            self.binders.push(binder);
        }
    }
}

/// Counts what `typed` used and what flows out of it where `stands`
/// says, read where `asked` stands.
#[rule]
pub(crate) fn place<'b>(
    asked: Asked,
    (mut using, typed, stands): (Using, Typed, Stands),
    world: &World<'b>,
) -> Result<Using, Refusal> {
    let here = Here::new(world, asked);
    match stands {
        Stands::Erased => {}
        Stands::Value | Stands::LabelEntry { .. } => using.counting.pass(world, typed),
        Stands::JoinFunction { .. } => {
            using.counting.add(world, typed);
        }
        Stands::Binder(at)
        | Stands::Taken(at)
        | Stands::Argument { at, .. }
        | Stands::Field { at, .. } => {
            let flows = using.counting.add(world, typed);
            if !flows.is_empty() {
                let hold = hold_of(
                    asked,
                    (at.type_, asked.context, at.mark, at.standing),
                    world,
                )
                .await?;
                // The fields of a value built flow out of it.
                match stands {
                    Stands::Field { field, .. } => using
                        .counting
                        .flow(Counting::slotted(flows, hold, true, field)),
                    Stands::Argument {
                        role: Role::Field(field),
                        ..
                    } => using
                        .counting
                        .flow(Counting::slotted(flows, hold, false, field)),
                    Stands::Argument {
                        role: Role::Parameter,
                        ..
                    } => using
                        .counting
                        .flow(Counting::slotted(flows, hold, false, 0)),
                    // The end of a cell takes the mark of its cell.
                    Stands::Argument { .. } if calls_end_of_cell(here) => {
                        using.counting.place(here, flows, Place::EndsCell(hold))?;
                    }
                    _ => using.counting.place(here, flows, Place::Binder(hold))?,
                }
            }
        }
        Stands::Callee => {
            let flows = using.counting.add(world, typed);
            using.counting.place(here, flows, Place::Once)?;
        }
        // What flows out is the field of what the value is.
        Stands::Projected(field) => {
            let flows = using.counting.add(world, typed);
            let flows = using.counting.projected(here, flows, field)?;
            using.counting.flow(flows);
        }
        Stands::Bound { hold, .. } => {
            let flows = using.counting.add(world, typed);
            using.counting.place(here, flows, Place::Binder(hold))?;
        }
        // The names a pattern opens of a path are its fields; of any
        // other value, new binders, the value taken apart.
        Stands::Opened { start, names } => {
            let path = world.flowing_path(typed);
            let flows = using.counting.add(world, typed);
            match (path, asked.standing) {
                (_, Standing::Erased) => {}
                // A record of no field has no name to carry its use:
                // opening it uses it whole.
                (Some(_), _) if names == 0 => using.counting.place(here, flows, Place::Once)?,
                (Some(path), _) => using.aliases.extend((0..names).map(|field| Alias {
                    level: start + field,
                    path: world.path_below(path, &[field]),
                })),
                (None, _) => {
                    using.counting.place(here, flows, Place::Once)?;
                    let type_ = world.answer(typed).type_;
                    using.opened = Some(scrutinee_hold(asked, (None, type_), world).await?);
                }
            }
        }
        // The value is taken apart, once; in a branch the paths below it
        // are the fields the branch binds.
        Stands::TakenApart => {
            let path = world.flowing_path(typed);
            let flows = using.counting.add(world, typed);
            let type_ = world.answer(typed).type_;
            let hold = scrutinee_hold(asked, (path, type_), world).await?;
            using.taken = Some(TakenUse { path, hold, flows });
        }
        // The body's value is the result, which counts once; a result
        // held `ghost` by the class of its type counts nothing of what
        // flows into it.
        Stands::Body(body) => {
            let flows = using.counting.add(world, typed);
            if body.standing != Standing::Erased && !flows.is_empty() {
                let hold = hold_of(
                    asked,
                    (body.result, body.context, None, body.standing),
                    world,
                )
                .await?;
                using.counting.place(here, flows, Place::Result(hold))?;
            }
            using.function = Some(body);
        }
    }
    Ok(using)
}

/// Takes what `event` says, read where `asked` stands.
#[rule]
pub(crate) fn event<'b>(
    asked: Asked,
    (mut using, event): (Using, Event),
    world: &World<'b>,
) -> Result<Using, Refusal> {
    let here = Here::new(world, asked);
    match event {
        // What flows out of a variable is the variable, where something
        // is counted; it is mentioned wherever it stands.
        Event::Variable(index) => {
            let level = world.depth(asked.context) - 1 - index;
            let uses = world.variable_uses(level, asked.term, !here.uncounted());
            let flows = using.counting.add_uses(world, uses);
            using.counting.flow(flows);
        }
        // A mention of an erased function stands only where no value
        // must exist.
        Event::Mention { type_, .. } => {
            let mut budget = Budget::new();
            if !here.uncounted()
                && matches!(
                    world.store.node(here.weak_head(&mut budget, type_)?),
                    Node::FunctionType {
                        kind: Kind::Erased,
                        ..
                    }
                )
            {
                let flows = using
                    .counting
                    .add_uses(world, world.erased_function_uses(asked.term));
                using.counting.flow(flows);
            }
        }
        Event::Call(call) => {
            // A call that gives a value of a type no value of which can
            // be built never returns.
            if !here.uncounted()
                && call.builds == Builds::Nothing
                && never_built(asked, (call.result, asked.context), world).await?
            {
                using.counting.diverge();
            }
            // A call of an erased function stands only where no value
            // must exist.
            if call.kind == Kind::Erased && !here.uncounted() {
                let flows = using
                    .counting
                    .add_uses(world, world.erased_function_uses(asked.term));
                using.counting.flow(flows);
            }
        }
        Event::Binds(binders) => using.binds(binders),
        Event::Moves => {}
        Event::Fields(fields) => {
            let hold = match fields.holding {
                Holding::Taken => using.branch_of.as_ref().map(|taken| taken.hold),
                Holding::Opened => using.opened.take(),
                Holding::Ghost => Some(Hold::Ghost),
            };
            if let Some(hold) = hold {
                let (mut binders, ended) = branch_binders(
                    asked,
                    (
                        fields.constructor,
                        fields.parameters,
                        (fields.start, fields.count, fields.context),
                        hold,
                    ),
                    world,
                )
                .await?;
                // A branch no value reaches never returns, and owes
                // nothing; fields bound where the path had ended end
                // nothing.
                if !fields.reached || (!fields.fresh && using.counting.diverges) {
                    for binder in &mut binders {
                        binder.ends = false;
                    }
                }
                if ended || !fields.reached {
                    using.counting.diverge();
                }
                using.binders.extend(binders);
            }
        }
        // The value taken apart is taken apart, once, where a branch of a
        // constructor is taken; the scrutinee given back to a default
        // branch stands where the branch puts it, and one the branch does
        // not name is taken apart there.
        Event::Through(fields) => {
            if let (Some(taken), false) = (using.branch_of.clone(), here.uncounted()) {
                match fields {
                    Some((start, count)) => {
                        let fields: Vec<u32> = (start..start + count).collect();
                        if let Some(path) = taken.path {
                            using.counting.through(world, path, &fields);
                        }
                        using.counting.place(here, taken.flows, Place::Once)?;
                    }
                    None => {
                        if !taken
                            .path
                            .is_some_and(|path| using.counting.uses_path(path))
                        {
                            using.counting.place(here, taken.flows, Place::Once)?;
                        }
                    }
                }
            }
        }
        // Where nothing is counted, a scope only mentions.
        Event::Close => {
            let (standing, outer) = match using.function {
                Some(body) => (body.standing, body.outer),
                None => (asked.standing, world.depth(asked.context)),
            };
            let counting = std::mem::take(&mut using.counting);
            using.counting = match standing {
                Standing::Erased => {
                    using.binders.clear();
                    using.aliases.clear();
                    counting.mentioned(outer)
                }
                _ => {
                    let mut counting = counting;
                    counting.alias(world, &std::mem::take(&mut using.aliases));
                    close(asked, (counting, std::mem::take(&mut using.binders)), world).await?
                }
            };
        }
        // What a `match` looks at; with no branch, it never ends.
        Event::Branches {
            branches,
            taken,
            rest,
        } => {
            let (hold, path) = using
                .taken
                .as_ref()
                .map_or((Hold::Ghost, None), |used| (used.hold, used.path));
            let others = branches.map(|branches| branches.uses.counting);
            match (rest, others) {
                (true, others) => {
                    using.pending = Some(Pending {
                        asked,
                        others,
                        taken,
                        hold,
                        path,
                    });
                }
                (false, Some(branched)) => {
                    let looks =
                        looks_at(asked, (taken, hold, path, branched.clone()), world).await?;
                    let flows = using.counting.add_uses(world, branched.uses(world));
                    using.counting.flow(flows);
                    let flows = using.counting.add_uses(world, looks);
                    using.counting.flow(flows);
                }
                (false, None) => using.counting.diverge(),
            }
        }
    }
    Ok(using)
}

/// What the rest of the rule used, closed, taken in after what was
/// placed before it: where it is the last branch of a value taken apart,
/// it meets the others there.
#[rule]
pub(crate) fn absorb<'b>(
    asked: Asked,
    (mut using, rest): (Using, Using),
    world: &World<'b>,
) -> Result<Using, Refusal> {
    let mut rest = rest.counting;
    if let Some(pending) = using.pending.take() {
        if asked.standing == Standing::Erased {
            let flows = using.counting.add_uses(world, rest.uses(world));
            using.counting.flow(flows);
            if let Some(others) = pending.others {
                using.counting.add_uses(world, others.uses(world));
            }
            return Ok(using);
        }
        if let Some(others) = pending.others {
            rest.join(world, others);
        }
        let looks = looks_at(
            pending.asked,
            (pending.taken, pending.hold, pending.path, rest.clone()),
            world,
        )
        .await?;
        let flows = using.counting.add_uses(world, rest.uses(world));
        using.counting.flow(flows);
        let flows = using.counting.add_uses(world, looks);
        using.counting.flow(flows);
        return Ok(using);
    }
    let flows = using.counting.add_uses(world, rest.uses(world));
    using.counting.flow(flows);
    Ok(using)
}

/// The share of the answer of the rule `asked` asks: what its parts
/// used. What is left of a function written inside another is what it
/// captures.
#[rule]
pub(crate) fn answer<'b>(asked: Asked, using: Using, world: &World<'b>) -> Result<Uses, Refusal> {
    debug_assert!(
        using.binders.is_empty() && using.aliases.is_empty(),
        "a scope that binds closes"
    );
    let Some(body) = using.function else {
        return Ok(using.counting.uses(world));
    };
    let counting = using.counting;
    let uses = match (asked.context == Context::EMPTY, body.standing) {
        (true, _) | (false, Standing::Erased) => counting.uses(world),
        // Every outer variable a tracked lambda mentions is erased there.
        (false, Standing::Tracked) => counting.mentioned(body.outer).uses(world),
        (false, Standing::Runs) => {
            captures(asked, (counting.clone(), body.join), world).await?;
            counting.uses(world)
        }
    };
    // What a function written inside another captures is objective
    // (LUS4028), but for that of a join point, which is code of the one
    // around.
    if asked.context != Context::EMPTY && !body.join {
        let at = Asked {
            context: body.context,
            ..asked
        };
        objective_captures(at, (uses, body.outer, body.kind, body.result), world).await?;
    }
    Ok(uses)
}

/// A record one branch used whole and another field by field, each
/// field once, is one use there: the fields `theirs` used of a path
/// `mine` used whole are a use of that path.
fn lift(world: &World<'_>, mine: &BTreeMap<Path, Count>, theirs: &mut BTreeMap<Path, Count>) {
    for path in mine.keys() {
        if theirs.contains_key(path) {
            continue;
        }
        let whole = world.path_node(*path);
        let below: Vec<Path> = theirs
            .keys()
            .filter(|part| {
                let node = world.path_node(**part);
                node.level == whole.level
                    && node.fields.len() > whole.fields.len()
                    && node.fields.starts_with(&whole.fields)
            })
            .copied()
            .collect();
        if below.is_empty() || below.iter().any(|part| theirs[part].times != Times::One) {
            continue;
        }
        let mut counts = below.iter().map(|part| theirs[part]);
        let first = counts.next().expect("a field used");
        let count = counts.fold(first, |kept, count| Count {
            times: Times::One,
            ..kept.sum(count)
        });
        for part in below {
            theirs.remove(&part);
        }
        theirs.insert(*path, count);
    }
}

impl Here<'_, '_> {
    /// The question about `term`, a part that stands where nothing is
    /// counted, in `context`.
    pub(crate) fn erased(self, term: Term, context: Context) -> Asked {
        Asked {
            standing: Standing::Erased,
            ..self.part(term, context, None)
        }
    }

    /// Whether this question stands where nothing is counted.
    pub(crate) fn uncounted(self) -> bool {
        self.asked.standing == Standing::Erased
    }
}

/// How a binder of `type_`, read in `context`, written with `mark`,
/// holds a value where `standing` says.
#[rule]
pub(crate) fn hold_of<'b>(
    asked: Asked,
    (type_, context, mark, standing): (Value, Context, Option<Class>, Standing),
    world: &World<'b>,
) -> Result<Hold, Refusal> {
    if standing == Standing::Erased || mark == Some(Class::Ghost) {
        return Ok(Hold::Ghost);
    }
    // Inside a value held `tracked`, a `ghost type` is read by its
    // fields.
    let property = match mark == Some(Class::Tracked) || standing == Standing::Tracked {
        true => Property::Fields,
        false => Property::Class,
    };
    let class = ask(world.property(property, type_, context, world.whole_clock()))
        .await
        .map_err(|refusal| world.placed(asked, refusal))?;
    Ok(Hold::of(TypeClass::of_word(class.0), mark, standing))
}

/// Where the fields of a value held `hold` are read: inside a value
/// held `tracked`, by the fields of a `ghost type`.
pub(crate) fn under(hold: Hold) -> Standing {
    match hold {
        Hold::Tracked => Standing::Tracked,
        _ => Standing::Runs,
    }
}

/// A field of a value: its type, its value and the mark of its binder.
#[derive(Clone, Copy, Debug)]
struct Field {
    type_: Value,
    whole: Value,
    mark: Option<Class>,
}

/// The fields of `whole`, of `type_`, a tuple type or a record; none
/// for another type.
fn fields_of(
    here: Here<'_, '_>,
    budget: &mut Budget,
    (type_, whole): (Value, Value),
) -> Result<Option<Vec<Field>>, Refusal> {
    let world = here.world;
    let head = here.read_type(budget, type_)?;
    let (closure, mut values, skip) = match world.store.node(head) {
        Node::TupleType(closure) => (closure, Vec::new(), 0),
        Node::Rigid {
            global,
            instance,
            arguments,
        } if world
            .source(global.source)
            .constructors(global.member)
            .len()
            == 1 =>
        {
            let (closure, parameters) = record_binders(here, budget, global, instance, arguments)?;
            let skip = parameters.len();
            (closure, parameters, skip)
        }
        _ => return Ok(None),
    };
    let reader = here.reader();
    let marks = binders_of(world, closure);
    let count = reader.binders(closure).saturating_sub(skip);
    let mut fields = Vec::with_capacity(count);
    for field in 0..count {
        let type_ = reader
            .binder_type(&mut budget.work(), closure, &values)
            .map_err(|wrong| here.refuse(wrong))?;
        let value = reader
            .project(&mut budget.work(), whole, field as u32)
            .map_err(|wrong| here.refuse(wrong))?;
        fields.push(Field {
            type_,
            whole: value,
            mark: marks.get(skip + field).copied().flatten(),
        });
        values.push(value);
    }
    Ok(Some(fields))
}

/// Each step of `fields` below a variable of `type_` whose value is
/// `whole`; none where a step is no field of a tuple or a record.
fn at_path(
    here: Here<'_, '_>,
    budget: &mut Budget,
    (type_, whole): (Value, Value),
    fields: &[u32],
) -> Result<Option<Vec<Field>>, Refusal> {
    let mut steps: Vec<Field> = Vec::with_capacity(fields.len());
    for &field in fields {
        let (type_, whole) = steps
            .last()
            .map_or((type_, whole), |step| (step.type_, step.whole));
        let Some(all) = fields_of(here, budget, (type_, whole))? else {
            return Ok(None);
        };
        let Some(&step) = all.get(field as usize) else {
            return Ok(None);
        };
        steps.push(step);
    }
    Ok(Some(steps))
}

/// Closes `binders`, the last bound in `counting`'s scope: the uses of
/// each are judged against how it holds its value, and leave. What flows
/// out of the scope from a binder counts once there.
#[rule]
pub(crate) fn close<'b>(
    asked: Asked,
    (mut counting, binders): (Counting, Vec<Binder>),
    world: &World<'b>,
) -> Result<Counting, Refusal> {
    if binders.is_empty() {
        return Ok(counting);
    }
    let levels = |level: u32| binders.iter().any(|binder| binder.level == level);
    counting.mentions.retain(|level, _| !levels(*level));
    // What flows out of the scope from a binder of it counts once there,
    // and flows on as its binder holds it.
    let mut flows = Vec::new();
    let mut closing: Vec<(Path, Flow)> = Vec::new();
    for flow in std::mem::take(&mut counting.flows) {
        match flow.what {
            Flowing::Path(path) if levels(world.path_node(path).level) => {
                counting.count(path, Count::once(flow.site));
                closing.push((path, flow));
            }
            Flowing::Counted(path) if levels(world.path_node(path).level) => {
                closing.push((path, flow));
            }
            _ => flows.push(flow),
        }
    }
    counting.flows = flows;
    let mut budget = Budget::new();
    for binder in binders {
        let mut used: Vec<(Box<[u32]>, Count)> = Vec::new();
        let paths: Vec<Path> = counting
            .counts
            .keys()
            .filter(|path| world.path_node(**path).level == binder.level)
            .copied()
            .collect();
        for path in paths {
            let count = counting.counts.remove(&path).expect("a path counted");
            used.push((world.path_node(path).fields.clone(), count));
        }
        if used.is_empty() && !binder.hold.once() {
            continue;
        }
        used.sort_by(|left, right| left.0.cmp(&right.0));
        let inside = Here::new(
            world,
            Asked {
                term: binder.site,
                context: binder.context,
                expected: None,
                ..asked
            },
        );
        let variable = world.store.variable(binder.level);
        let fault = move |usage, fields: &[u32], site: Term, other: Option<Term>| {
            world.fault(
                Asked {
                    term: site,
                    ..asked
                },
                Wrong::Usage {
                    usage,
                    path: world.use_path(binder.level, fields),
                    other,
                },
            )
        };
        // Each path used, with what the paths above it used.
        for index in 0..used.len() {
            let (fields, own) = used[index].clone();
            let mut count = own;
            for (above, their) in &used[..index] {
                if fields.starts_with(above) && above.len() < fields.len() {
                    count = their.sum(count);
                }
            }
            let mut hold = binder.hold;
            let mut type_ = binder.type_;
            if !fields.is_empty() {
                let Some(steps) = at_path(inside, &mut budget, (binder.type_, variable), &fields)?
                else {
                    continue;
                };
                for step in steps {
                    let own = hold_of(
                        inside.asked,
                        (step.type_, binder.context, step.mark, under(hold)),
                        world,
                    )
                    .await?;
                    hold = hold.field(own);
                    type_ = step.type_;
                }
            }
            // A value that holds the mark of a cell is taken where its
            // cell ends, or opened: it never leaves the frame. A type
            // that holds one is used once.
            if let (true, Some(site)) = (hold.once(), count.misplaced)
                && holds_mark(inside.asked, (type_, binder.context), world).await?
            {
                return Err(world.fault(
                    Asked {
                        term: site,
                        ..asked
                    },
                    Wrong::FrameMarkOutOfPlace {
                        path: world.use_path(binder.level, &fields),
                    },
                ));
            }
            let path = world.use_path(binder.level, &fields);
            for &(_, flow) in closing.iter().filter(|(closed, _)| *closed == path) {
                counting.flow(vec![Flow {
                    what: Flowing::Closed { path, hold },
                    ..flow
                }]);
            }
            match hold {
                Hold::Free => {}
                Hold::Ghost => {
                    if let Some(site) = count.valued {
                        return Err(fault(Usage::ErasedUsed, &fields, site, None));
                    }
                }
                Hold::Linear | Hold::Tracked => {
                    if let (Hold::Linear, Some(site)) = (hold, count.copied) {
                        return Err(fault(Usage::Copied, &fields, site, None));
                    }
                    if let (Hold::Tracked, Some(site)) = (hold, count.runs) {
                        return Err(fault(Usage::TokenWhereValueRuns, &fields, site, None));
                    }
                    match count.times {
                        Times::One => {}
                        Times::Many => {
                            let site = count.second.unwrap_or(count.first);
                            return Err(fault(Usage::UsedTwice, &fields, site, Some(count.first)));
                        }
                        Times::Disagree => {
                            return Err(fault(Usage::BranchesDisagree, &fields, count.first, None));
                        }
                    }
                }
            }
        }
        // An end never reached owes nothing it leaves unused, but the
        // value that ended the path.
        if counting.diverges && !binder.ends {
            continue;
        }
        // Each part held once that no use reaches: a part some use is
        // below is read for its fields.
        let mut parts: Vec<(Vec<u32>, Hold)> = vec![(Vec::new(), binder.hold)];
        while let Some((fields, hold)) = parts.pop() {
            if used.iter().any(|(above, _)| fields.starts_with(above)) {
                continue;
            }
            let below = used
                .iter()
                .any(|(path, _)| path.starts_with(&fields) && path.len() > fields.len());
            if !below {
                if hold.once() {
                    return Err(fault(Usage::NeverUsed, &fields, binder.site, None));
                }
                continue;
            }
            let Some(steps) = at_path(inside, &mut budget, (binder.type_, variable), &fields)?
            else {
                continue;
            };
            let (type_, whole) = steps
                .last()
                .map_or((binder.type_, variable), |step| (step.type_, step.whole));
            let Some(all) = fields_of(inside, &mut budget, (type_, whole))? else {
                continue;
            };
            for (field, step) in all.into_iter().enumerate() {
                let own = hold_of(
                    inside.asked,
                    (step.type_, binder.context, step.mark, under(hold)),
                    world,
                )
                .await?;
                let mut path = fields.clone();
                path.push(field as u32);
                parts.push((path, hold.field(own)));
            }
        }
    }
    Ok(counting)
}

/// Whether a value of `type_`, read in `context`, holds the mark of a
/// cell in the frame.
#[rule]
fn holds_mark<'b>(
    asked: Asked,
    (type_, context): (Value, Context),
    world: &World<'b>,
) -> Result<bool, Refusal> {
    let holds = ask(world.property(
        Property::Holds(Sought::Frame),
        type_,
        context,
        world.whole_clock(),
    ))
    .await
    .map_err(|refusal| world.placed(asked, refusal))?;
    Ok(holds.0 != 0)
}

/// Refuses what a function written inside another uses of the
/// variables around it, where it runs (`language/syntax.md`, Functions,
/// LUS4004): each of them held otherwise than `ghost`, or, for the
/// function of a join point, held once.
#[rule]
pub(crate) fn captures<'b>(
    asked: Asked,
    (counting, join): (Counting, bool),
    world: &World<'b>,
) -> Result<(), Refusal> {
    for (path, site, hold) in around(asked, counting, world).await? {
        let refused = match join {
            true => hold.once(),
            false => hold != Hold::Ghost,
        };
        if refused {
            return Err(world.fault(
                Asked {
                    term: site,
                    ..asked
                },
                Wrong::Captured { path, join },
            ));
        }
    }
    Ok(())
}

/// Whether what `counting` used of the variables around `asked` runs
/// something: a use of one held once (rule 5 of Rules, a `match` whose
/// value nothing keeps).
#[rule]
pub(crate) fn runs_something<'b>(
    asked: Asked,
    counting: Counting,
    world: &World<'b>,
) -> Result<bool, Refusal> {
    let around = around(asked, counting, world).await?;
    Ok(around.iter().any(|(_, _, hold)| hold.once()))
}

/// Each variable bound in `asked`'s context that `counting` used: a path
/// of it, where it was first used, and how its binder holds it where
/// code runs.
#[rule]
fn around<'b>(
    asked: Asked,
    counting: Counting,
    world: &World<'b>,
) -> Result<Vec<(Path, Term, Hold)>, Refusal> {
    let depth = world.depth(asked.context);
    let mut seen: Vec<u32> = Vec::new();
    let mut around = Vec::new();
    let counts: Vec<(Path, Count)> = counting.counts.into_iter().collect();
    for (path, count) in counts {
        let level = world.path_node(path).level;
        if level >= depth || seen.contains(&level) {
            continue;
        }
        seen.push(level);
        let index = depth - 1 - level;
        let Some(type_) = world.type_of(asked.context, index) else {
            continue;
        };
        let mark = world.mark_of(asked.context, index);
        let hold = hold_of(asked, (type_, asked.context, mark, Standing::Runs), world).await?;
        around.push((path, count.first, hold));
    }
    Ok(around)
}

/// Refuses what a function written inside another captures that is not
/// objective (`language/syntax.md`, What no lambda captures, LUS4028):
/// each variable bound below `outer` that `uses` mentions outside a type,
/// whose type `Capturable` does not hold of, read with no fact and then
/// with the facts of `asked`'s context. An erased function whose
/// `result` is objective under its binders captures anything.
#[rule]
pub(crate) fn objective_captures<'b>(
    asked: Asked,
    (uses, outer, kind, result): (Uses, u32, Kind, Value),
    world: &World<'b>,
) -> Result<(), Refusal> {
    let captured: Vec<(u32, Term)> = world
        .mentions(uses)
        .into_iter()
        .filter(|(level, _)| *level < outer)
        .collect();
    if captured.is_empty()
        || (kind == Kind::Erased && judged(asked, (Judgment::Objective, result), world).await?)
    {
        return Ok(());
    }
    let depth = world.depth(asked.context);
    for (level, site) in captured {
        let Some(type_) = world.type_of(asked.context, depth - 1 - level) else {
            continue;
        };
        if !judged(asked, (Judgment::Capturable, type_), world).await? {
            return Err(world.fault(
                Asked {
                    term: site,
                    ..asked
                },
                Wrong::CapturedFact {
                    path: world.use_path(level, &[]),
                },
            ));
        }
    }
    Ok(())
}

/// Whether `judgment` holds of `type_` in `asked`'s context: with no
/// fact, or where that fails, with its variables of a proposition or a
/// judgment as the facts. O(the variables of the context) where the
/// first fails.
#[rule]
fn judged<'b>(
    asked: Asked,
    (judgment, type_): (Judgment, Value),
    world: &World<'b>,
) -> Result<bool, Refusal> {
    let property = Property::Judgment(judgment);
    let alone = ask(world.property(property, type_, asked.context, world.whole_clock()))
        .await
        .map_err(|refusal| world.placed(asked, refusal))?;
    if Judged::of_word(alone.0).holds() {
        return Ok(true);
    }
    let here = Here::new(world, asked);
    let reader = here.reader();
    let mut budget = Budget::new();
    let mut facts = Vec::new();
    for index in 0..world.depth(asked.context) {
        let Some(fact) = world.type_of(asked.context, index) else {
            continue;
        };
        let mut work = budget.work();
        let of_judgment = judgment_goal(reader, &mut work, fact)
            .map_err(|wrong| here.refuse(wrong))?
            .is_some();
        if of_judgment
            || reader
                .is_proposition(&mut work, fact)
                .map_err(|wrong| here.refuse(wrong))?
        {
            facts.push(fact);
        }
    }
    if facts.is_empty() {
        return Ok(false);
    }
    let with_facts = ask(world.property_asked(PropertyAsked {
        property,
        type_,
        context: asked.context,
        clock: world.whole_clock(),
        facts: world.store.values(&facts),
        standing: Standings::NONE,
        inside: None,
        matching: Matching::NONE,
    }))
    .await
    .map_err(|refusal| world.placed(asked, refusal))?;
    Ok(Judged::of_word(with_facts.0).holds())
}

/// Why a count is refused (LUS4001).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Usage {
    /// A path used once is used again; the fault's other place is the
    /// first use.
    UsedTwice,
    /// A path used once is not used on a path of the code.
    NeverUsed,
    /// A path used once is used by one branch and not by another.
    BranchesDisagree,
    /// A path used once flows into a binder held `free`.
    Copied,
    /// An erased path stands where a value must exist.
    ErasedUsed,
    /// A token stands where a value of the program runs.
    TokenWhereValueRuns,
}

/// Whether no value of `type_`, read in `context`, can be built (rule 5
/// of Rules): a path that holds one has ended, and owes nothing it
/// leaves unused.
#[rule]
pub(crate) fn never_built<'b>(
    asked: Asked,
    (type_, context): (Value, Context),
    world: &World<'b>,
) -> Result<bool, Refusal> {
    let built = ask(world.property(Property::Built, type_, context, world.whole_clock()))
        .await
        .map_err(|refusal| world.placed(asked, refusal))?;
    Ok(built.0 == 0)
}

#[cfg(test)]
mod tests {
    use luminus_terms::{
        Acts, Binder, Block, Class, Default, Kind, Known, Member, MemoryFormer, Table, Target,
        Term, TermBuilder, Variable,
    };

    use crate::world::Wrong;
    use crate::{Verdict, admit};

    fn binder(type_: Term, mark: Option<Class>) -> Binder {
        Binder {
            type_,
            name: None,
            mark,
            constant: false,
            default: Default::Written,
        }
    }

    /// The binders `T: ghost Type, at: Pointer(T)`, bound, and a term
    /// built under them.
    fn cell_binders(
        builder: &mut TermBuilder,
        pointer: Member,
    ) -> (Variable, Binder, Variable, Binder) {
        let types = builder.sort(None, None);
        let of = builder.bind();
        let held = builder.variable(of);
        let pointer = builder.mention(Target::Own(pointer), None);
        let address_type = builder.application(pointer, &[held]);
        let at = builder.bind();
        (
            of,
            binder(types, Some(Class::Ghost)),
            at,
            binder(address_type, None),
        )
    }

    /// `Frame(T, at)` of the variables `of` and `at`.
    fn frame_of(builder: &mut TermBuilder, frame: Member, of: Variable, at: Variable) -> Term {
        let frame = builder.mention(Target::Own(frame), None);
        let (of, at) = (builder.variable(of), builder.variable(at));
        builder.application(frame, &[of, at])
    }

    /// A block of `Unit`, `Pointer`, `Frame` and `end_cell`, and a
    /// definition that takes a mark and ends its cell where `ends`, or
    /// gives the mark back otherwise.
    fn mark_taken(ends: bool) -> Block {
        let mut builder = TermBuilder::new();
        let [unit, nothing, pointer, frame, end_cell, taker] =
            std::array::from_fn(|_| builder.reserve());
        let proposition = builder.sort(Some(Class::Proposition), None);
        builder.former(unit, proposition, 0, None);
        let unit_type = builder.mention(Target::Own(unit), None);
        builder.constructor(nothing, unit, unit_type);
        builder.state_known(unit, Some(Known::Unit));

        let types = builder.sort(None, None);
        let of = builder.bind();
        let free = builder.sort(Some(Class::Free), None);
        let type_ = builder.function_type(Kind::Erased, &[(of, binder(types, None))], free);
        builder.external(pointer, type_);
        builder.state_known(
            pointer,
            Some(Known::Former {
                table: Some(Table::Address),
                memory: Some(MemoryFormer::Pointer),
                cells: None,
            }),
        );

        let (of, of_binder, at, at_binder) = cell_binders(&mut builder, pointer);
        let tracked = builder.sort(Some(Class::Tracked), None);
        let type_ =
            builder.function_type(Kind::Erased, &[(of, of_binder), (at, at_binder)], tracked);
        builder.external(frame, type_);
        builder.state_known(frame, Some(Known::Frame));

        let (of, of_binder, at, at_binder) = cell_binders(&mut builder, pointer);
        let access_type = builder.mention(Target::Own(unit), None);
        let access = builder.bind();
        let mark_type = frame_of(&mut builder, frame, of, at);
        let mark = builder.bind();
        let result = builder.mention(Target::Own(unit), None);
        let type_ = builder.function_type(
            Kind::Runs,
            &[
                (of, of_binder),
                (at, at_binder),
                (access, binder(access_type, None)),
                (mark, binder(mark_type, None)),
            ],
            result,
        );
        builder.external(end_cell, type_);
        builder.state_known(end_cell, Some(Known::EndCell));

        // The type of the definition, then its function.
        let binders = |builder: &mut TermBuilder| {
            let (of, of_binder, at, at_binder) = cell_binders(builder, pointer);
            let mark_type = frame_of(builder, frame, of, at);
            let mark = builder.bind();
            let result = match ends {
                true => builder.mention(Target::Own(unit), None),
                false => frame_of(builder, frame, of, at),
            };
            (
                [
                    (of, of_binder),
                    (at, at_binder),
                    (mark, binder(mark_type, None)),
                ],
                result,
            )
        };
        let (written, result) = binders(&mut builder);
        let type_ = builder.function_type(Kind::Runs, &written, result);
        let (written, _) = binders(&mut builder);
        let [(of, _), (at, _), (mark, _)] = written;
        let body = match ends {
            true => {
                let end_cell = builder.mention(Target::Own(end_cell), None);
                let nothing = builder.mention(Target::Own(nothing), None);
                let (of, at, mark) = (
                    builder.variable(of),
                    builder.variable(at),
                    builder.variable(mark),
                );
                builder.application(end_cell, &[of, at, nothing, mark])
            }
            false => builder.variable(mark),
        };
        let function = builder.function(Kind::Runs, &written, body);
        builder.define(taker, type_, function);
        builder.close_cycle(&[(taker, &[], Box::default())]);
        let rank = std::num::NonZeroU32::MIN;
        builder.set_acts(taker, Acts::Yes { rank });
        builder.freeze().unwrap()
    }

    #[test]
    fn a_mark_is_taken_where_its_cell_ends_and_nowhere_else() {
        assert_eq!(admit(&mark_taken(true)), Verdict::Admitted);
        assert!(matches!(
            admit(&mark_taken(false)),
            Verdict::Refused(fault) if matches!(fault.wrong, Wrong::FrameMarkOutOfPlace { .. })
        ));
    }
}

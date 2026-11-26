//! The count of uses (`language/theory.md`, Classes, Where marks are
//! written, rule 1 of Rules; `language/syntax.md`, Inductive types,
//! Functions, Blocks; `language/memory.md`, Records).
//!
//! **What a count answers** (`Uses`), a question of its own over a typing
//! that holds (`answers.rs`, `count`): what the term used, a count for each
//! path, as if it stood where a use counts once;
//! and what flows out of it, the paths its value is (a variable, a field
//! of one, what a block or each branch ends in), each with where it was
//! written. A path is a variable, by its level, and the fields taken of
//! it: a use of `v` alone is a use of each of its fields.
//!
//! **A count** is one use, many, or a disagreement of two branches
//! (`Times`), with the first two places used, the branch where branches
//! first disagreed on it, and the first place of each kind of position
//! that a class may refuse: where the path flowed into a binder held
//! `free`, where a value of the program runs, where a value must exist.
//! Counts add (one and one is many, a disagreement stays one) and
//! branches join path by path (many in a branch stays many, a path one
//! branch leaves is a disagreement, met at the later branch, which is
//! said at its body, the part it placed last). What flows out
//! of the parts of one rule adds too: a path that flows out twice, as two
//! fields of a tuple, is placed twice. Of two branches, a path that flows
//! out of both flows out of the join as it flows out of the first, unless
//! the two place it at other holds (their slots differ), where it flows
//! out as each flows. A path that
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
//! rule's that places the body. A term where nothing is counted uses
//! nothing, and its count is not replayed.
//!
//! **Placing a part** is its rule's (`answers.rs`), replayed by the count:
//! it adds the part's count, and counts what flows out of it by where it stands (`Place`,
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
//! the program runs. Each fault is said at the step that meets it
//! (`language/errors.md`): a second use where it is; a token two
//! branches disagree on where they meet, since a token one path leaves
//! leaves the meeting (`language/syntax.md`, Where paths meet); a value
//! a path ends without using at its binder, the value of a binding, the
//! body of the branch whose fields it is, else the rule that binds it. A
//! path used once that no use reaches is never
//! used, unless the end is never reached, but the binder that ended the
//! path, which holds a value none of which can be built; a record used field by field
//! is read for the fields it holds once. The fields a pattern opens of a
//! path are that path's fields (`Alias`); in the branch of a `match` on
//! a path, the fields below it are the branch's fields, and the
//! scrutinee given back to a default branch, which does not take it
//! apart, is used where the branch uses it and nowhere else there. What flows out of a scope from a binder of it counts once
//! there, and flows on as its binder held it (`Flowing::Closed`): one
//! held `linear` placed where it is copied, held `tracked` where a
//! value runs, or held `ghost` where a value must exist, is refused as
//! that binder would be.
//!
//! **Captures.** What a function that runs, written inside another, uses
//! of the variables around it stands where a value runs: a variable held
//! otherwise than `ghost` is LUS4004. The function of a join point is
//! code of the one around, and reads all but what is used once, which is
//! LUS4004 too. Every variable around a tracked lambda is erased there.
//! The typing of a term carries the variables it mentions outside a type,
//! erased or not (`Mentions`); a function written inside another, of any
//! kind, captures none whose type `Capturable` does not hold of (LUS4028),
//! but an erased one whose result is objective.
//!
//! **What a `match` looks at** (rule 5 of Rules, `looks_at`):
//! one that runs on a value out of the program that is no constant, or on
//! one in the program whose type keeps no tag (`class::needs_tag`), where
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

use crate::evaluate::Reader;
use luminus_rules::{
    Datum, InRun, PlacedNowhere, Question, Refusal, Region, ask, indices, region, require, waits,
};
use std::collections::BTreeMap;

use luminus_structures::{Array, Dictionary, Handle};
use luminus_terms::{Class, Form, Judgment, Kind, Known, SourcePlace, Term};

use crate::World;
use crate::features::answers::{
    BinderList, Body, Builds, Event, Hold, Holding, Role, Stands, hold_of,
};
use crate::features::properties::Fit;
use crate::features::properties::judgments::Judged;
use crate::features::properties::{
    Matching, Property, PropertyAsked, Sought, Standing as Standings,
};
use crate::features::taking_apart::{TakenApart, fitting_built, record_binders};
use crate::features::{Here, never_built, weak_head};
use crate::propositions::erased_binder;
use crate::propositions::judgment_goal;
use crate::questions::TypingQuestion;
use crate::values::{Global, Instance, Node, Value};
use crate::world::{Asked, Clock, Context, Fault, Site, Standing, Typed, Wrong};

/// A variable, by its level, and the fields taken of it. Paths are
/// ordered by what they are (`PathNode`), never by their handles.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Path(Handle<PathNode>);

/// A path: by its level, then by its fields.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct PathNode {
    pub(crate) level: u32,
    pub(crate) fields: Box<[u32]>,
}

/// Counts by what each path is, the path beside its count.
type ByPath<'w> = BTreeMap<&'w PathNode, (Path, Count)>;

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
    first: Site,
    second: Option<Site>,
    /// Where it flowed into a binder held `free`.
    copied: Option<Site>,
    /// Where it stood where a value of the program runs.
    runs: Option<Site>,
    /// Where it stood where a value must exist.
    valued: Option<Site>,
    /// Where it was taken other than at the binder of a `Frame` of the
    /// end of a cell: a value that holds a mark may be taken nowhere
    /// else (LUS4031).
    misplaced: Option<Site>,
    /// Where two branches first disagreed on it: the branch, the later
    /// of the two, whose meeting with the ones before it met it.
    left: Option<Site>,
}

impl Count {
    fn once(site: Site) -> Count {
        Count {
            times: Times::One,
            first: site,
            second: None,
            copied: None,
            runs: None,
            valued: None,
            misplaced: Some(site),
            left: None,
        }
    }

    /// Two uses, `self` first. A disagreement met before stays the first
    /// fault in the source; after one use, a path that uses it again uses
    /// it twice.
    fn sum(self, other: Count) -> Count {
        Count {
            times: match self.times {
                Times::Disagree => Times::Disagree,
                _ => Times::Many,
            },
            first: self.first,
            second: self.second.or(Some(other.first)),
            copied: self.copied.or(other.copied),
            runs: self.runs.or(other.runs),
            valued: self.valued.or(other.valued),
            misplaced: self.misplaced.or(other.misplaced),
            left: self.left.or(other.left),
        }
    }

    /// What two branches used, `other` the later. A second use inside a
    /// branch is met before the branches meet, as is a disagreement of
    /// the earlier branch.
    fn join(self, other: Count) -> Count {
        Count {
            times: match (self.times, other.times) {
                (Times::Many | Times::Disagree, _) => self.times,
                (Times::One, times) => times,
            },
            first: self.first,
            second: self.second.or(other.second),
            copied: self.copied.or(other.copied),
            runs: self.runs.or(other.runs),
            valued: self.valued.or(other.valued),
            misplaced: self.misplaced.or(other.misplaced),
            left: self.left.or(other.left),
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

    /// What a branch used that another did not, the two meeting at the
    /// branch `at`, where a disagreement is met.
    fn alone(self, at: Option<Site>) -> Count {
        match self.times {
            Times::Many => self,
            Times::One | Times::Disagree => Count {
                times: Times::Disagree,
                left: self.left.or(at),
                ..self
            },
        }
    }
}

impl World<'_> {
    /// What `uses` says, each site not placed at a node placed at
    /// `place`: the count of a hole that stands for that node. O(the
    /// counts and flows of `uses`).
    pub fn placed_uses(&self, uses: Uses, place: luminus_terms::SourcePlace) -> Uses {
        let Some(node) = self.uses_node(uses) else {
            return uses;
        };
        let at = |site: Option<Site>| site.map(|site| site.placed(place));
        let counts = node.counts.iter().map(|&(path, count)| {
            let count = Count {
                first: count.first.placed(place),
                second: at(count.second),
                copied: at(count.copied),
                runs: at(count.runs),
                valued: at(count.valued),
                misplaced: at(count.misplaced),
                left: at(count.left),
                ..count
            };
            (path, count)
        });
        let flows = node.flows.iter().map(|&flow| Flow {
            site: flow.site.placed(place),
            ..flow
        });
        Uses(Some(self.uses.intern(UsesNode {
            counts: counts.collect(),
            flows: flows.collect(),
            diverges: node.diverges,
        })))
    }
}

/// What flows out of a term.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Flow {
    what: Flowing,
    site: Site,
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

/// What a term used and what flows out of it: nothing, or a node. The
/// answer of its count (`questions.rs`, `Count`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default, Datum)]
pub struct Uses(Option<Handle<UsesNode>>);

/// The variables a term mentions outside a type, erased or not, each by
/// its level with where it is first mentioned, sorted: what a function
/// written around it captures (LUS4028). Where a term stands changes
/// nothing of it, so it is the typing's.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Mentions(Option<Handle<Box<[Mention]>>>);

/// A variable mentioned, by its level, with where it is first mentioned.
pub(crate) type Mention = (u32, Term);

impl World<'_> {
    /// The variables `mentions` names, each with where it is first
    /// mentioned.
    pub(crate) fn mentioned(&self, mentions: Mentions) -> &[(u32, Term)] {
        mentions
            .0
            .map_or(&[], |mentions| self.mentions.get(mentions))
    }
}

/// What a rule mentions of the parts placed so far
/// (`features/answers.rs`): each part's, but one placed where nothing
/// runs (`Stands::Erased`), and each variable the rule is; a scope that
/// closes keeps what is bound around it. O(log the variables mentioned)
/// for each mention.
#[derive(Clone, Copy, Default, Debug)]
pub(crate) struct Mentioning(Dictionary<u32, Term>);

impl Mentioning {
    /// The variable at `level` is mentioned at `site`, where it was not
    /// before.
    fn mention(&mut self, world: &World<'_>, level: u32, site: Term) {
        if self.0.get(&level, world).is_none() {
            self.0 = self.0.insert(level, site, world);
        }
    }

    pub(crate) fn place(&mut self, world: &World<'_>, typed: Typed, stands: Stands) {
        if let Stands::Erased = stands {
            return;
        }
        for &(level, site) in world.mentioned(world.answer(typed).mentions) {
            self.mention(world, level, site);
        }
    }

    pub(crate) fn event(&mut self, world: &World<'_>, asked: Asked, event: Event) {
        match event {
            Event::Variable(index) => {
                let level = world.depth(asked.context) - 1 - index;
                self.mention(world, level, asked.term);
            }
            Event::Close => {
                let outer = world.depth(asked.context);
                let around = self.0.entries(world).into_iter();
                self.0 = Dictionary::of(around.filter(|(level, _)| *level < outer), world);
            }
            _ => {}
        }
    }

    /// What `other` mentions, after what this does.
    pub(crate) fn absorb(mut self, world: &World<'_>, other: Mentioning) -> Mentioning {
        for (level, site) in other.0.entries(world) {
            self.mention(world, level, site);
        }
        self
    }

    /// Two branches met: what either mentions, whether its end is
    /// reached or not.
    pub(crate) fn join(self, world: &World<'_>, other: Mentioning) -> Mentioning {
        self.absorb(world, other)
    }

    pub(crate) fn answer(self, world: &World<'_>) -> Mentions {
        let entries = self.0.entries(world);
        match entries.is_empty() {
            true => Mentions(None),
            false => Mentions(Some(world.mentions.intern(entries.into_boxed_slice()))),
        }
    }
}

impl World<'_> {
    /// Each path a term used, or whose value flows out of it: its
    /// variable's level and the fields taken of it. What the search for
    /// tokens reads of the statements before a request, a token on such a
    /// path being spent there (`luminus_elaboration`, `tokens.rs`).
    /// O(the paths).
    pub fn used_paths(&self, uses: Uses) -> Vec<(u32, Box<[u32]>)> {
        let Some(node) = self.uses_node(uses) else {
            return Vec::new();
        };
        let counted = node.counts.iter().map(|(path, _)| *path);
        let flowing = node.flows.iter().filter_map(|flow| match &flow.what {
            Flowing::Path(path) | Flowing::Counted(path) => Some(*path),
            _ => None,
        });
        counted
            .chain(flowing)
            .map(|path| {
                let node = self.path_node(path);
                (node.level, node.fields.clone())
            })
            .collect()
    }
}

impl Uses {
    /// Each variable a term used or whose value flows out of it, by its
    /// level, with where it was first written: what a part the checker
    /// computes mentions (`constants.rs`).
    pub(crate) fn variables(self, world: &World<'_>) -> Vec<(u32, Site)> {
        let Some(node) = world.uses_node(self) else {
            return Vec::new();
        };
        let counted = node
            .counts
            .iter()
            .map(|(path, count)| (world.path_node(*path).level, count.first));
        let flowing = node.flows.iter().filter_map(|flow| match &flow.what {
            Flowing::Path(path) | Flowing::Counted(path) => {
                Some((world.path_node(*path).level, flow.site))
            }
            _ => None,
        });
        counted.chain(flowing).collect()
    }
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct UsesNode {
    counts: Box<[(Path, Count)]>,
    flows: Box<[Flow]>,
    /// The end of the term is never reached.
    diverges: bool,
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

    /// The counts, by path.
    fn counted(&self, counts: Dictionary<Path, Count>) -> Vec<(Path, Count)> {
        counts.entries_by(self, |first, second| {
            self.path_node(*first).cmp(self.path_node(*second))
        })
    }

    /// The counts, by what each path is.
    fn by_path(&self, counts: Dictionary<Path, Count>) -> ByPath<'_> {
        self.counted(counts)
            .into_iter()
            .map(|(path, count)| (self.path_node(path), (path, count)))
            .collect()
    }

    fn uses_node(&self, uses: Uses) -> Option<&UsesNode> {
        uses.0.map(|id| self.uses.get(id))
    }

    /// What flows out of a variable of `level`, written at `site`.
    pub(crate) fn variable_uses(&self, level: u32, site: Term) -> Uses {
        self.flowing(Flow {
            what: Flowing::Path(self.use_path(level, &[])),
            site: Site::Term(site),
            slot: None,
            field: 0,
            tuple: false,
        })
    }

    /// What flows out of a mention or a call of an erased function.
    pub(crate) fn erased_function_uses(&self, site: Term) -> Uses {
        self.flowing(Flow {
            what: Flowing::ErasedFunction,
            site: Site::Term(site),
            slot: None,
            field: 0,
            tuple: false,
        })
    }

    /// What flows out of a `match` at `site` that looks at nothing.
    pub(crate) fn looks_at_nothing(&self, site: Term) -> Uses {
        self.flowing(Flow {
            what: Flowing::LooksAtNothing,
            site: Site::Term(site),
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
        })))
    }

    /// What flows out of what used `uses`.
    fn flows(&self, uses: Uses) -> &[Flow] {
        self.uses_node(uses).map_or(&[], |node| &node.flows)
    }

    /// The one path that flows out of what used `uses`, where exactly one
    /// does.
    pub(crate) fn flowing_path(&self, uses: Uses) -> Option<Path> {
        match self.flows(uses) {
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
#[derive(Clone, Copy, Default, Debug)]
pub(crate) struct Counting {
    counts: Dictionary<Path, Count>,
    flows: Array<Flow>,
    diverges: bool,
}

impl Counting {
    /// Adds what `uses` used, and gives back what flows out of it.
    pub(crate) fn add_uses<'w>(&mut self, world: &'w World<'_>, uses: Uses) -> &'w [Flow] {
        let Some(node) = world.uses_node(uses) else {
            return &[];
        };
        for &(path, count) in &node.counts {
            self.count(world, path, count);
        }
        self.diverges |= node.diverges;
        &node.flows
    }

    /// Adds what `uses` used, and what flows out of it flows out of the
    /// rule too.
    pub(crate) fn pass(&mut self, world: &World<'_>, uses: Uses) {
        let flows = self.add_uses(world, uses);
        self.flow(world, flows);
    }

    /// What flows out of the rule besides what flowed before: each flow
    /// is placed where the rule's value is.
    pub(crate) fn flow(&mut self, world: &World<'_>, flows: &[Flow]) {
        self.flows = self.flows.extended(flows.iter().copied(), world);
    }

    /// What flows out of either of two branches, this one and the one
    /// whose flows are `others`: a path that flows out of both flows out
    /// as it does of this branch, where both place it at the same slots.
    fn flow_either(&mut self, world: &World<'_>, others: Array<Flow>) {
        let slots = |flows: &[Flow], what: Flowing| {
            let mut slots: Vec<Option<Hold>> = flows
                .iter()
                .filter(|flow| flow.what == what)
                .map(|flow| flow.slot)
                .collect();
            slots.sort_by_key(|slot| slot.map(|hold| hold as u8));
            slots
        };
        let mine = self.flows.read(world);
        let others = others.read(world);
        let added: Vec<Flow> = others
            .iter()
            .filter(|flow| {
                let theirs = slots(others, flow.what);
                let kept = slots(mine, flow.what);
                kept.is_empty() || kept != theirs
            })
            .copied()
            .collect();
        self.flow(world, &added);
    }

    /// The rule never ends.
    pub(crate) fn diverge(&mut self) {
        self.diverges = true;
    }

    fn count(&mut self, world: &World<'_>, path: Path, count: Count) {
        let count = match self.counts.get(&path, world) {
            Some(kept) => kept.sum(count),
            None => count,
        };
        self.counts = self.counts.insert(path, count, world);
    }

    /// Counts `flows` where they stand: the faults met, each of a flow of
    /// its own, which the count goes on past (`FaultMet`).
    pub(crate) fn place<R: Copy>(
        &mut self,
        here: Here<'_, '_, R>,
        flows: &[Flow],
        place: Place,
    ) -> Vec<Refusal> {
        let world = here.world;
        let mut met = Vec::new();
        for &flow in flows {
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
                Flowing::Path(path) => self.count(world, path, count),
                Flowing::Counted(path) => {
                    let count = match self.counts.get(&path, world) {
                        Some(kept) => kept.placed(count),
                        None => count,
                    };
                    self.counts = self.counts.insert(path, count, world);
                }
                Flowing::ErasedFunction if count.valued.is_some() => {
                    met.push(world.site_fault(here.asked, site, Wrong::ErasedRuns));
                }
                Flowing::ErasedFunction => {}
                Flowing::Closed { path, hold } => {
                    let usage = match hold {
                        Hold::Linear if count.copied.is_some() => Some(Usage::Copied),
                        Hold::Tracked if count.runs.is_some() => Some(Usage::TokenWhereValueRuns),
                        Hold::Ghost if count.valued.is_some() => Some(Usage::ErasedUsed),
                        _ => None,
                    };
                    if let Some(usage) = usage {
                        met.push(world.site_fault(
                            here.asked,
                            site,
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
                    met.push(world.site_fault(here.asked, site, Wrong::NothingToLookAt));
                }
            }
        }
        met
    }

    /// The flows of the field `field`, held `hold`, of a value built, a
    /// tuple where `tuple` says: they flow out with it.
    pub(crate) fn slotted(flows: &[Flow], hold: Hold, tuple: bool, field: u32) -> Vec<Flow> {
        flows
            .iter()
            .map(|flow| Flow {
                slot: Some(flow.slot.map_or(hold, |slot| hold.field(slot))),
                field,
                tuple,
                ..*flow
            })
            .collect()
    }

    /// Counts what flows out of a value whose field `field` is read
    /// (`language/memory.md`, Records), and gives back what flows out of
    /// the field. Of a variable, the path below it. Of a value built
    /// there, each other field is counted as its slot holds it, and one
    /// held once is left with a value no name holds (`PartLeft`); the
    /// field read flows on where it is held once or `ghost`, so the place
    /// it reaches says whether an erased value may stand there, and is
    /// counted as its slot holds it where it is held `free`.
    pub(crate) fn projected<R: Copy>(
        &mut self,
        here: Here<'_, '_, R>,
        flows: &[Flow],
        field: u32,
    ) -> (Vec<Flow>, Vec<Refusal>) {
        let world = here.world;
        let mut out = Vec::new();
        let mut met = Vec::new();
        for &flow in flows {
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
                (_, Some(slot)) if flow.field == field && slot != Hold::Free => out.push(Flow {
                    slot: None,
                    tuple: false,
                    ..flow
                }),
                (_, Some(slot)) if flow.field != field && slot.once() => {
                    met.push(world.site_fault(here.asked, flow.site, Wrong::PartLeft));
                }
                (_, Some(slot)) => {
                    let unslotted = Flow {
                        slot: None,
                        tuple: false,
                        ..flow
                    };
                    met.extend(self.place(here, &[unslotted], Place::Binder(slot)));
                }
            }
        }
        (out, met)
    }

    /// What two branches used: `other` after `self`, the later branch
    /// said at `at`.
    pub(crate) fn join(&mut self, world: &World<'_>, mut other: Counting, at: Option<Site>) {
        match (self.diverges, other.diverges) {
            (true, false) => {
                *self = other;
                return;
            }
            (false, true) => return,
            _ => {}
        }
        // A path that flows out of one branch alone is used there, once.
        self.flows_alone(world, other.flows);
        other.flows_alone(world, self.flows);
        let mut mine = world.by_path(self.counts);
        let mut theirs = world.by_path(other.counts);
        lift(world, &mine, &mut theirs);
        lift(world, &theirs, &mut mine);
        let mut joined = Vec::new();
        for (node, (path, count)) in mine {
            let count = match theirs.remove(node) {
                Some((_, their)) => count.join(their),
                None => count.alone(at),
            };
            joined.push((path, count));
        }
        for (path, count) in theirs.into_values() {
            joined.push((path, count.alone(at)));
        }
        self.counts = Dictionary::of(joined, world);
        self.flow_either(world, other.flows);
    }

    /// Counts once each path that flows out of this branch and not out
    /// of the other, whose flows are `others`.
    fn flows_alone(&mut self, world: &World<'_>, others: Array<Flow>) {
        let others = others.read(world);
        let alone: Vec<Flow> = self
            .flows
            .read(world)
            .iter()
            .filter(|flow| {
                matches!(flow.what, Flowing::Path(_))
                    && !others.iter().any(|other| other.what == flow.what)
            })
            .copied()
            .collect();
        if alone.is_empty() {
            return;
        }
        for flow in &alone {
            if let Flowing::Path(path) = flow.what {
                self.count(world, path, Count::once(flow.site));
            }
        }
        let flows = self.flows.read(world).iter().map(|kept| match kept.what {
            Flowing::Path(path) if alone.iter().any(|flow| flow.what == kept.what) => Flow {
                what: Flowing::Counted(path),
                ..*kept
            },
            _ => *kept,
        });
        self.flows = Array::of(flows, world);
    }

    /// The counts of the paths `moves` picks, each in order of the paths
    /// taken out and counted again where `to` puts it.
    fn recount(
        &mut self,
        world: &World<'_>,
        moves: impl Fn(Path) -> bool,
        to: impl Fn(&mut Counting, Path, Count),
    ) {
        let moved: Vec<(Path, Count)> = world
            .counted(self.counts)
            .into_iter()
            .filter(|(path, _)| moves(*path))
            .collect();
        for (path, count) in moved {
            self.counts = self.counts.remove(&path, world);
            to(self, path, count);
        }
    }

    /// Gives the uses of each variable `aliases` names to the path it
    /// stands for.
    pub(crate) fn alias(&mut self, world: &World<'_>, aliases: &[Alias]) {
        if aliases.is_empty() {
            return;
        }
        let alias_of = |level: u32| aliases.iter().find(|alias| alias.level == level);
        self.recount(
            world,
            |path| alias_of(world.path_node(path).level).is_some(),
            |counting, path, count| {
                let node = world.path_node(path);
                let alias = alias_of(node.level).expect("an alias of the level");
                counting.count(world, world.path_below(alias.path, &node.fields), count);
            },
        );
        let flows = self.flows.read(world).iter().map(|&flow| match flow.what {
            Flowing::Path(path) | Flowing::Counted(path) => {
                let node = world.path_node(path);
                let Some(alias) = alias_of(node.level) else {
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
        });
        self.flows = Array::of(flows, world);
    }

    /// In the branch of a `match` on `scrutinee` that binds `fields`, a
    /// path below the scrutinee is a path below the field it goes
    /// through, and the scrutinee whole is each field.
    pub(crate) fn through(&mut self, world: &World<'_>, scrutinee: Path, fields: &[u32]) {
        let root = world.path_node(scrutinee);
        self.recount(
            world,
            |path| {
                let node = world.path_node(path);
                node.level == root.level && node.fields.starts_with(&root.fields)
            },
            |counting, path, count| {
                let node = world.path_node(path);
                match node.fields.get(root.fields.len()) {
                    Some(&field) => match fields.get(field as usize) {
                        Some(&level) => {
                            let rest = &node.fields[root.fields.len() + 1..];
                            counting.count(world, world.use_path(level, rest), count);
                        }
                        None => counting.count(world, path, count),
                    },
                    None => {
                        for &level in fields {
                            counting.count(world, world.use_path(level, &[]), count);
                        }
                    }
                }
            },
        );
    }

    /// The answer of what the rule used.
    pub(crate) fn uses(self, world: &World<'_>) -> Uses {
        if self.counts.is_empty() && self.flows.is_empty() && !self.diverges {
            return Uses::default();
        }
        Uses(Some(world.uses.intern(UsesNode {
            counts: world.counted(self.counts).into_boxed_slice(),
            flows: self.flows.read(world).into(),
            diverges: self.diverges,
        })))
    }
}

/// Whether the rule `here` asks is a call of the member stated
/// `EndCell`. O(1).
fn calls_end_of_cell<R: Copy>(here: Here<'_, '_, R>) -> bool {
    let world = here.world;
    let Form::Application { function, .. } = world.source(here.asked.source).form(here.asked.term)
    else {
        return false;
    };
    let source = here.asked.source;
    let Form::Mention(target, site) = world.source(source).form(function) else {
        return false;
    };
    let reader = here.reader();
    let (global, _) = reader.global(source, Instance::OWN, target, site);
    reader.known(global) == Some(Known::EndCell)
}

/// What a `match`, or a statement of a sequence, reads of the value it
/// takes apart: the path it is, where it is one, how it is held, and
/// what flows out of it.
#[derive(Clone, Copy, Debug)]
pub(crate) struct TakenUse {
    pub(crate) path: Option<Path>,
    pub(crate) hold: Hold,
    pub(crate) flows: Array<Flow>,
}

/// The branches of a value a statement takes apart, whose rest is one
/// more branch: the statement, what the other branches used, the type
/// taken apart and how it is used.
#[derive(Clone, Copy, Debug)]
struct Pending {
    asked: Asked,
    others: Option<Counting>,
    taken: TakenApart,
    hold: Hold,
    path: Option<Path>,
}

/// What the parts of a rule used, as they are placed (`answers.rs`),
/// and what its scope owes where it closes.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Using {
    /// Where the rule stands.
    standing: Standing,
    counting: Counting,
    /// The binders bound in the scope, which close where it does.
    binders: Array<Closing>,
    /// The names a pattern opened of a path, which are its fields.
    aliases: Array<Alias>,
    /// The value the rule takes apart, which its branches read.
    taken: Option<TakenUse>,
    /// The value taken apart that this is a branch of.
    branch_of: Option<TakenUse>,
    /// How the value a pattern opened, which is no path, is held.
    opened: Option<Hold>,
    pending: Option<Pending>,
    /// The body of the function the rule is, and where it stands.
    function: Option<(Body, Standing)>,
    /// Whether the path was reached before the value of the binding
    /// placed last, whose binder ends the path only so.
    reached_before_value: Option<bool>,
    /// The node of the value of the binding placed last, where its
    /// question stands for one: its binder is said there.
    bound_at: Option<SourcePlace>,
    /// The node of the part placed last, where its question stands for
    /// one: a branch places its body last, and is said there.
    placed_at: Option<SourcePlace>,
}

impl Using {
    /// What a rule standing at `standing` starts from: nothing used.
    pub(crate) fn at(standing: Standing) -> Using {
        Using {
            standing,
            counting: Counting::default(),
            binders: Array::new(),
            aliases: Array::new(),
            taken: None,
            branch_of: None,
            opened: None,
            pending: None,
            function: None,
            reached_before_value: None,
            bound_at: None,
            placed_at: None,
        }
    }

    /// Where the rule stands.
    pub(crate) fn standing(&self) -> Standing {
        self.standing
    }

    /// Where its scope stands: the body of the function the rule is, or
    /// the rule.
    fn scope(&self) -> Standing {
        self.function
            .map_or(self.standing, |(_, standing)| standing)
    }

    /// What a branch of the rule starts from: the value taken apart.
    pub(crate) fn branch(&self) -> Using {
        Using {
            branch_of: self.taken,
            ..Using::at(self.standing)
        }
    }

    /// What two branches used: `other` after `self`, said at the part
    /// it placed last, its body.
    pub(crate) fn join(mut self, world: &World<'_>, other: Using) -> Using {
        let at = other.placed_at.map(Site::Node);
        self.counting.join(world, other.counting, at);
        self
    }

    /// What a branch met from `self` starts from: no part placed yet.
    pub(crate) fn entering(self) -> Using {
        Using {
            placed_at: None,
            ..self
        }
    }

    /// Binds `binders`: one that holds a value none of which can be built
    /// ends the path, and is owed where it is bound, where the path
    /// reached it: the binder of a value, before the value was placed,
    /// since the value may be what ends the path.
    fn binds(&mut self, world: &World<'_>, binders: &[Closing]) {
        let reached = self.reached_before_value.take().unwrap_or(true);
        let at = self.bound_at.take();
        for &binder in binders {
            let binder = Closing {
                ends: binder.ends && reached,
                node: binder.node.or(at),
                ..binder
            };
            if binder.ends {
                self.counting.diverge();
            }
            self.binders = self.binders.with(binder, world);
        }
    }
}

/// A binder to close, as its scope holds it: its level, how it holds its
/// value, its type, read in `context`, where it is written, which a fault
/// names where no use stands, and whether it ends the path it is bound
/// on: it holds a value of a type none of which can be built, and the
/// path had not ended.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Closing {
    pub(crate) level: u32,
    pub(crate) hold: Hold,
    pub(crate) type_: Value,
    pub(crate) context: Context,
    pub(crate) site: Term,
    /// The node of the source it is bound at, where the count knows it:
    /// a binding's value, a branch's body.
    pub(crate) node: Option<SourcePlace>,
    pub(crate) ends: bool,
}

/// How the binders `binders` a rule binds hold their values where their
/// scope stands at `standing`, read where `asked` reads: held otherwise
/// than `ghost` where code runs, a binder written so holds nothing chosen
/// at compile time; and the first that may end the path and holds a value
/// none of which can be built ends it, where something is counted.
#[waits]
fn closing<'w, 'b>(
    asked: Asked,
    (binders, standing): (BinderList, Standing),
    world: &'w World<'b>,
) -> Result<Array<Closing>, Refusal> {
    let mut closing = Array::new();
    let mut ended = false;
    for at in indices(0..binders.read(world).len()) {
        let binder = binders.read(world)[at];
        let (type_, context) = (binder.type_, binder.context);
        let hold = match standing {
            Standing::Erased => Hold::Ghost,
            _ => hold_of(asked, (type_, context, binder.mark, standing), world).await?,
        };
        // A binder in the program holds nothing chosen at compile time
        // (`properties/chooses.rs`).
        if let (Standing::Runs, false, Some(written)) =
            (standing, hold == Hold::Ghost, binder.written)
        {
            let at = Asked {
                term: written,
                context,
                expected: None,
                ..asked
            };
            require(world.fits(at, type_, context, Fit::InProgram), ()).await;
        }
        let ends = binder.may_end
            && !ended
            && standing != Standing::Erased
            && never_built(asked, (type_, context), world).await?;
        ended |= ends;
        let binder = Closing {
            level: binder.level,
            hold,
            type_,
            context,
            site: binder.site,
            node: None,
            ends,
        };
        closing = closing.with(binder, world);
    }
    Ok(closing)
}

/// Where a part placed as `stands` stands, the rule that places it
/// standing at `standing`, read where `asked` reads; and what the checker
/// computes of it there (`constants.rs`). Nothing is counted in a part
/// placed where nothing runs, a field marked `ghost`, the value of a
/// `ghost` or `constant` binding, nor in the body of an erased function or
/// one the checker runs; the body of a tracked function is tracked. An
/// argument is erased at a binder the call holds erased whatever its type
/// (a key, a binder of an erased function or of one the checker runs, of
/// a type former, a constructor's parameter), at one marked `ghost` or of
/// a proposition or a sort, and at one that holds its value `ghost` by the
/// class of its type (`language/theory.md`, Counting). Where code runs the
/// checker computes a constant, the argument of a key at a call of a
/// function that runs, and each argument of a call of a function it runs
/// that is not erased by its binder.
#[waits]
pub(crate) fn part_standing<'w, 'b>(
    asked: Asked,
    (standing, part, stands): (Standing, TypingQuestion, Stands),
    world: &'w World<'b>,
) -> Result<Standing, Refusal> {
    if standing == Standing::Erased {
        return Ok(Standing::Erased);
    }
    match stands {
        Stands::Erased => Ok(Standing::Erased),
        Stands::Field { at, .. } if at.mark == Some(Class::Ghost) => Ok(Standing::Erased),
        Stands::Bound {
            ghost, constant, ..
        } => {
            if constant && standing == Standing::Runs {
                ask(world.computed(world.typing_asked(part))).await?;
            }
            match ghost || constant {
                true => Ok(Standing::Erased),
                false => Ok(standing),
            }
        }
        Stands::Argument {
            at,
            role,
            key,
            join,
            ..
        } => {
            let here = Here::new(world, asked).in_run(region().await);
            let ruled = key
                || matches!(at.of, Kind::Erased | Kind::Checked)
                || matches!(role, Role::Former | Role::Parameter);
            // Whether the binder is read as erased: where a call of a
            // function the checker runs computes it, or nothing before
            // says it is.
            let read = (standing == Standing::Runs && at.of == Kind::Checked) || !ruled;
            let by_binder = read
                && erased_binder(here.reader(), at.mark, at.type_)
                    .await
                    .map_err(|wrong| here.refuse(wrong))?;
            let computes = standing == Standing::Runs
                && match at.of {
                    Kind::Runs => key,
                    Kind::Checked => !by_binder,
                    Kind::Erased | Kind::Tracked => false,
                };
            if computes {
                ask(world.computed(world.typing_asked(part))).await?;
                if let (true, Some(level)) = (key, join) {
                    here.decided_since(level)?;
                }
            }
            if ruled || by_binder {
                return Ok(Standing::Erased);
            }
            let held = at.held(standing);
            let hold = hold_of(asked, (at.type_, asked.context, at.mark, held), world).await?;
            match hold {
                Hold::Ghost => Ok(Standing::Erased),
                _ => Ok(standing),
            }
        }
        Stands::Body(body) => Ok(body.body_standing(standing)),
        Stands::Value
        | Stands::Binder(_)
        | Stands::Taken(_)
        | Stands::Field { .. }
        | Stands::Callee
        | Stands::Projected(_)
        | Stands::Opened { .. }
        | Stands::TakenApart
        | Stands::JoinFunction { .. }
        | Stands::LabelEntry { .. } => Ok(standing),
    }
}

/// Counts what `typed`, whose count is `uses`, used and what flows out of
/// it where `stands` says, read where `asked` stands.
#[waits]
pub(crate) fn place<'w, 'b>(
    asked: Asked,
    (mut using, typed, uses, stands): (Using, Typed, Uses, Stands),
    world: &'w World<'b>,
) -> Result<Using, Refusal> {
    let here = Here::new(world, asked);
    using.placed_at = world.typed_node(typed).or(using.placed_at);
    match stands {
        Stands::Erased => {}
        Stands::Value | Stands::LabelEntry { .. } => using.counting.pass(world, uses),
        Stands::JoinFunction { .. } => {
            using.counting.add_uses(world, uses);
        }
        Stands::Binder(at)
        | Stands::Taken(at)
        | Stands::Argument { at, .. }
        | Stands::Field { at, .. } => {
            let flows = using.counting.add_uses(world, uses);
            if !flows.is_empty() {
                let held = at.held(using.standing);
                let hold = hold_of(asked, (at.type_, asked.context, at.mark, held), world).await?;
                // The fields of a value built flow out of it.
                match stands {
                    Stands::Field { field, .. } => using
                        .counting
                        .flow(world, &Counting::slotted(flows, hold, true, field)),
                    Stands::Argument {
                        role: Role::Field(field),
                        ..
                    } => using
                        .counting
                        .flow(world, &Counting::slotted(flows, hold, false, field)),
                    Stands::Argument {
                        role: Role::Parameter,
                        ..
                    } => using
                        .counting
                        .flow(world, &Counting::slotted(flows, hold, false, 0)),
                    // The end of a cell takes the mark of its cell.
                    Stands::Argument { .. } if calls_end_of_cell(here) => {
                        let met = using.counting.place(here, flows, Place::EndsCell(hold));
                        gone_past(Array::of(met, world), world).await;
                    }
                    _ => {
                        let met = using.counting.place(here, flows, Place::Binder(hold));
                        gone_past(Array::of(met, world), world).await;
                    }
                }
            }
        }
        Stands::Callee => {
            let flows = using.counting.add_uses(world, uses);
            let met = using.counting.place(here, flows, Place::Once);
            gone_past(Array::of(met, world), world).await;
        }
        // What flows out is the field of what the value is.
        Stands::Projected(field) => {
            let flows = using.counting.add_uses(world, uses);
            let met = {
                let (flows, met) = using.counting.projected(here, flows, field);
                using.counting.flow(world, &flows);
                Array::of(met, world)
            };
            gone_past(met, world).await;
        }
        Stands::Bound { mark, type_, .. } => {
            using.reached_before_value = Some(!using.counting.diverges);
            using.bound_at = world.typed_node(typed);
            let flows = using.counting.add_uses(world, uses);
            if !flows.is_empty() {
                let hold =
                    hold_of(asked, (type_, asked.context, mark, using.standing), world).await?;
                let met = using.counting.place(here, flows, Place::Binder(hold));
                gone_past(Array::of(met, world), world).await;
            }
        }
        // The names a pattern opens of a path are its fields; of any
        // other value, new binders, the value taken apart.
        Stands::Opened { start, names } => {
            let path = world.flowing_path(uses);
            let flows = using.counting.add_uses(world, uses);
            match (path, using.standing) {
                (_, Standing::Erased) => {}
                // A record of no field has no name to carry its use:
                // opening it uses it whole.
                (Some(_), _) if names == 0 => {
                    let met = using.counting.place(here, flows, Place::Once);
                    gone_past(Array::of(met, world), world).await;
                }
                (Some(path), _) => {
                    let aliases = (0..names).map(|field| Alias {
                        level: start + field,
                        path: world.path_below(path, &[field]),
                    });
                    using.aliases = using.aliases.extended(aliases, world);
                }
                (None, _) => {
                    let met = using.counting.place(here, flows, Place::Once);
                    gone_past(Array::of(met, world), world).await;
                    let type_ = world.answer(typed).type_;
                    let opened = (None, type_, using.standing);
                    using.opened = Some(scrutinee_hold(asked, opened, world).await?);
                }
            }
        }
        // The value is taken apart, once; in a branch the paths below it
        // are the fields the branch binds.
        Stands::TakenApart => {
            let path = world.flowing_path(uses);
            let flows = using.counting.add_uses(world, uses);
            let type_ = world.answer(typed).type_;
            let hold = scrutinee_hold(asked, (path, type_, using.standing), world).await?;
            let flows = Array::of(flows.iter().copied(), world);
            using.taken = Some(TakenUse { path, hold, flows });
        }
        // The body's value is the result, which counts once; a result
        // held `ghost` by the class of its type counts nothing of what
        // flows into it. The result of a function that runs, where code
        // runs, holds nothing chosen at compile time.
        Stands::Body(body) => {
            let standing = body.body_standing(using.standing);
            if standing == Standing::Runs && body.kind == Kind::Runs {
                let in_program = world.fits(asked, body.result, body.context, Fit::InProgram);
                require(in_program, ()).await;
            }
            let flows = using.counting.add_uses(world, uses);
            if standing != Standing::Erased && !flows.is_empty() {
                let hold =
                    hold_of(asked, (body.result, body.context, None, standing), world).await?;
                let met = using.counting.place(here, flows, Place::Result(hold));
                gone_past(Array::of(met, world), world).await;
            }
            using.function = Some((body, standing));
        }
    }
    Ok(using)
}

/// Takes what `event` says, read where `asked` stands.
#[waits]
pub(crate) fn event<'w, 'b>(
    asked: Asked,
    (mut using, event, branched): (Using, Event, Option<Using>),
    world: &'w World<'b>,
) -> Result<Using, Refusal> {
    let here = Here::new(world, asked);
    match event {
        // What flows out of a variable is the variable, where something
        // is counted; it is mentioned wherever it stands.
        Event::Variable(index) => {
            if using.standing != Standing::Erased {
                let level = world.depth(asked.context) - 1 - index;
                let uses = world.variable_uses(level, asked.term);
                let flows = using.counting.add_uses(world, uses);
                using.counting.flow(world, flows);
            }
        }
        // A mention of an erased function, or of a declared value its
        // mark holds `ghost` (`language/syntax.md`, Declared values: an
        // erased constant), stands only where no value must exist.
        Event::Mention { global, type_ } => {
            let erased = using.standing != Standing::Erased && {
                let head = weak_head(asked, type_, world).await?;
                let kind = match world.store.node(head) {
                    Node::FunctionType { kind, .. } => {
                        Some(crate::features::typing::kind_of(asked, kind, world).await?)
                    }
                    _ => None,
                };
                kind == Some(Kind::Erased) || declared_ghost(asked, (global, type_), world).await?
            };
            if erased {
                let flows = using
                    .counting
                    .add_uses(world, world.erased_function_uses(asked.term));
                using.counting.flow(world, flows);
            }
        }
        Event::Call(call) => {
            // A call that gives a value of a type no value of which can
            // be built never returns.
            if using.standing != Standing::Erased
                && call.builds == Builds::Nothing
                && never_built(asked, (call.result, asked.context), world).await?
            {
                using.counting.diverge();
            }
            // A call of an erased function stands only where no value
            // must exist.
            if call.kind == Kind::Erased && using.standing != Standing::Erased {
                let flows = using
                    .counting
                    .add_uses(world, world.erased_function_uses(asked.term));
                using.counting.flow(world, flows);
            }
        }
        Event::Binds(binders) => {
            let closing = closing(asked, (binders, using.scope()), world).await?;
            using.binds(world, closing.read(world));
        }
        Event::Moves => {}
        Event::Fields(fields) => {
            let hold = match fields.holding {
                Holding::Taken => using.branch_of.map(|taken| taken.hold),
                Holding::Opened => using.opened.take(),
                Holding::Ghost => Some(Hold::Ghost),
            };
            if let Some(hold) = hold {
                let (binders, ended) = branch_binders(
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
                let ends = !ended && fields.reached && (fields.fresh || !using.counting.diverges);
                if ended || !fields.reached {
                    using.counting.diverge();
                }
                // A branch's fields are said at its body, placed last.
                let node = using.placed_at;
                let binders = binders.read(world).iter().map(|&binder| Closing {
                    ends: binder.ends && ends,
                    node,
                    ..binder
                });
                using.binders = using.binders.extended(binders, world);
            }
        }
        // The value taken apart is taken apart, once, where a branch of a
        // constructor is taken. A default branch does not take it apart:
        // the scrutinee given back to it stands where the branch puts it,
        // and one the branch does not use is left there.
        Event::Through(fields) => {
            if let (Some(taken), false, Some((start, count))) =
                (using.branch_of, using.standing == Standing::Erased, fields)
            {
                if let Some(path) = taken.path {
                    let fields: Vec<u32> = (start..start + count).collect();
                    using.counting.through(world, path, &fields);
                }
                let met = using
                    .counting
                    .place(here, taken.flows.read(world), Place::Once);
                gone_past(Array::of(met, world), world).await;
            }
        }
        // Where nothing is counted, a scope counts nothing.
        Event::Close => {
            let standing = using.scope();
            let mut counting = using.counting;
            let binders = using.binders;
            let aliases = using.aliases;
            using.binders = Array::new();
            using.aliases = Array::new();
            using.counting = match standing {
                Standing::Erased => Counting::default(),
                _ => {
                    counting.alias(world, aliases.read(world));
                    close(asked, (counting, binders), world).await?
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
                .map_or((Hold::Ghost, None), |used| (used.hold, used.path));
            // What the branches used, as the replay of their log gave it.
            let others = branches.and(branched).map(|branched| branched.counting);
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
                    let looked = (taken, hold, path, branched, using.standing);
                    let looks = looks_at(asked, looked, world).await?;
                    let flows = using.counting.add_uses(world, branched.uses(world));
                    using.counting.flow(world, flows);
                    let flows = using.counting.add_uses(world, looks);
                    using.counting.flow(world, flows);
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
#[waits]
pub(crate) fn absorb<'w, 'b>(
    (mut using, rest): (Using, Using),
    world: &'w World<'b>,
) -> Result<Using, Refusal> {
    let mut rest = rest.counting;
    if let Some(pending) = using.pending.take() {
        if using.standing == Standing::Erased {
            let flows = using.counting.add_uses(world, rest.uses(world));
            using.counting.flow(world, flows);
            if let Some(others) = pending.others {
                using.counting.add_uses(world, others.uses(world));
            }
            return Ok(using);
        }
        if let Some(others) = pending.others {
            rest.join(world, others, None);
        }
        let looked = (
            pending.taken,
            pending.hold,
            pending.path,
            rest,
            using.standing,
        );
        let looks = looks_at(pending.asked, looked, world).await?;
        let flows = using.counting.add_uses(world, rest.uses(world));
        using.counting.flow(world, flows);
        let flows = using.counting.add_uses(world, looks);
        using.counting.flow(world, flows);
        return Ok(using);
    }
    let flows = using.counting.add_uses(world, rest.uses(world));
    using.counting.flow(world, flows);
    Ok(using)
}

/// The count of the rule `asked` asks: what its parts used. What is left
/// of a function written inside another is what it captures.
#[waits]
pub(crate) fn answer<'w, 'b>(
    asked: Asked,
    using: Using,
    world: &'w World<'b>,
) -> Result<Uses, Refusal> {
    debug_assert!(
        using.binders.is_empty() && using.aliases.is_empty(),
        "a scope that binds closes"
    );
    let Some((body, standing)) = using.function else {
        return Ok(using.counting.uses(world));
    };
    let counting = using.counting;
    match (asked.context == Context::EMPTY, standing) {
        (true, _) | (false, Standing::Erased) => Ok(counting.uses(world)),
        // Every outer variable a tracked lambda uses is erased there.
        (false, Standing::Tracked) => Ok(Uses::default()),
        (false, Standing::Runs) => {
            captures(asked, (counting, body.join), world).await?;
            Ok(counting.uses(world))
        }
    }
}

/// A record one branch used whole and another field by field, each
/// field once, is one use there: the fields `theirs` used of a path
/// `mine` used whole are a use of that path.
fn lift<'w>(world: &'w World<'_>, mine: &ByPath<'w>, theirs: &mut ByPath<'w>) {
    for (&whole, &(path, _)) in mine {
        if theirs.contains_key(whole) {
            continue;
        }
        let below: Vec<&PathNode> = theirs
            .keys()
            .filter(|node| {
                node.level == whole.level
                    && node.fields.len() > whole.fields.len()
                    && node.fields.starts_with(&whole.fields)
            })
            .copied()
            .collect();
        if below.is_empty() || below.iter().any(|part| theirs[part].1.times != Times::One) {
            continue;
        }
        let mut counts = below.iter().map(|part| theirs[part].1);
        let first = counts.next().expect("a field used");
        let count = counts.fold(first, |kept, count| Count {
            times: Times::One,
            ..kept.sum(count)
        });
        for part in below {
            theirs.remove(part);
        }
        theirs.insert(world.path_node(path), (path, count));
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
#[waits]
fn fields_of<'w, 'b>(
    here: Here<'w, 'b>,
    (type_, whole): (Value, Value),
) -> Result<Option<Vec<Field>>, Refusal> {
    let world = here.world;
    let head = here
        .reader()
        .read_type(type_)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    let (closure, mut values, skip) = match world.store.node(head) {
        Node::TupleType(closure) => (closure, &[][..], 0),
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
            let (closure, parameters) = record_binders(here, global, instance, arguments).await?;
            // A constructor of no binder builds a record of no field.
            let Some(closure) = closure else {
                return Ok(Some(Vec::new()));
            };
            let parameters = here.freeze(&parameters);
            let skip = parameters.len();
            (closure, parameters, skip)
        }
        _ => return Ok(None),
    };
    let reader = here.reader();
    let marks = here.freeze(&world.binder_marks(closure));
    let count = reader.binders(closure).saturating_sub(skip);
    let mut fields: &[Field] = &[];
    for field in 0..count {
        let type_ = reader
            .binder_type(closure, values)
            .await
            .map_err(|wrong| here.refuse(wrong))?;
        let value = reader
            .project(whole, field as u32)
            .await
            .map_err(|wrong| here.refuse(wrong))?;
        fields = here.with(
            fields,
            Field {
                type_,
                whole: value,
                mark: marks.get(skip + field).copied().flatten(),
            },
        );
        values = here.with(values, value);
    }
    Ok(Some(fields.to_vec()))
}

/// The fields of the part at `fields` below a variable of `type_` whose
/// value is `whole`; none where a step is no field of a tuple or a record.
#[waits]
fn fields_at_path<'w, 'b, 'a>(
    inside: Here<'w, 'b>,
    read: (Value, Value),
    fields: &'a [u32],
) -> Result<Option<Vec<Field>>, Refusal> {
    let Some(last) = at_path(inside, read, fields)
        .await?
        .map(|steps| steps.last().map_or(read, |step| (step.type_, step.whole)))
    else {
        return Ok(None);
    };
    fields_of(inside, last).await
}

/// The variables of `context` that are facts: a judgment, or of a type
/// that is a proposition.
#[waits]
fn facts_in<'w, 'b>(reader: Reader<'w, 'b>, context: Context) -> Result<Vec<Value>, Wrong> {
    let world = reader.world;
    let mut facts: &[Value] = &[];
    for index in 0..world.depth(context) {
        let Some(fact) = world.type_of(context, index) else {
            continue;
        };
        if judgment_goal(reader, fact).await?.is_some() || reader.is_proposition(fact).await? {
            facts = reader.with(facts, fact);
        }
    }
    Ok(facts.to_vec())
}

/// Whether the variable at the root of `path`, read in `context`, is
/// closed; false where there is no path.
#[waits]
fn path_closed<'w, 'b>(
    world: &'w World<'b>,
    region: Region<'w>,
    (clock, context): (Clock, Context),
    path: Option<Path>,
) -> Result<bool, Wrong> {
    match path {
        Some(path) => {
            world
                .closed_variable(region, clock, context, world.path_node(path).level)
                .await
        }
        None => Ok(false),
    }
}

/// Each step of `fields` below a variable of `type_` whose value is
/// `whole`; none where a step is no field of a tuple or a record.
#[waits]
fn at_path<'w, 'b, 'a>(
    here: Here<'w, 'b>,
    (type_, whole): (Value, Value),
    fields: &'a [u32],
) -> Result<Option<Vec<Field>>, Refusal> {
    let mut steps: &[Field] = &[];
    for at in 0..fields.len() {
        let field = fields[at];
        let (type_, whole) = steps
            .last()
            .map_or((type_, whole), |step: &Field| (step.type_, step.whole));
        let Some(step) = fields_of(here, (type_, whole))
            .await?
            .and_then(|all| all.get(field as usize).copied())
        else {
            return Ok(None);
        };
        steps = here.with(steps, step);
    }
    Ok(Some(steps.to_vec()))
}

/// Closes `binders`, the last bound in `counting`'s scope: the uses of
/// each are judged against how it holds its value, and leave. What flows
/// out of the scope from a binder counts once there.
#[waits]
pub(crate) fn close<'w, 'b>(
    asked: Asked,
    (mut counting, binders): (Counting, Array<Closing>),
    world: &'w World<'b>,
) -> Result<Counting, Refusal> {
    if binders.is_empty() {
        return Ok(counting);
    }
    let levels = |level: u32| {
        binders
            .read(world)
            .iter()
            .any(|binder| binder.level == level)
    };
    // What flows out of the scope from a binder of it counts once there,
    // and flows on as its binder holds it.
    let closing = {
        let mut flows = Vec::new();
        let mut closing: Vec<(Path, Flow)> = Vec::new();
        for &flow in counting.flows.read(world) {
            match flow.what {
                Flowing::Path(path) if levels(world.path_node(path).level) => {
                    counting.count(world, path, Count::once(flow.site));
                    closing.push((path, flow));
                }
                Flowing::Counted(path) if levels(world.path_node(path).level) => {
                    closing.push((path, flow));
                }
                _ => flows.push(flow),
            }
        }
        counting.flows = Array::of(flows, world);
        Array::of(closing, world)
    };
    for at in indices(0..binders.len()) {
        let binder = binders.read(world)[at];
        // The paths of the binder used, by their fields.
        let used = {
            let mut used: Vec<(Path, Count)> = world
                .counted(counting.counts)
                .into_iter()
                .filter(|(path, _)| world.path_node(*path).level == binder.level)
                .collect();
            for (path, _) in &used {
                counting.counts = counting.counts.remove(path, world);
            }
            used.sort_by(|(left, _), (right, _)| {
                world
                    .path_node(*left)
                    .fields
                    .cmp(&world.path_node(*right).fields)
            });
            Array::of(used, world)
        };
        if used.is_empty() && !binder.hold.once() {
            continue;
        }
        let inside = Here::new(
            world,
            Asked {
                term: binder.site,
                context: binder.context,
                expected: None,
                ..asked
            },
        )
        .in_run(region().await);
        let variable = world.store.variable(binder.level);
        // Where the binder is written: a fault no use stands for is said
        // there.
        let bound_at = binder.node.map_or(Site::Term(binder.site), Site::Node);
        let fault = move |usage, fields: &[u32], site: Site, other: Option<Site>| {
            world.site_fault(
                asked,
                site,
                Wrong::Usage {
                    usage,
                    path: world.use_path(binder.level, fields),
                    other,
                },
            )
        };
        // Each path used, with what the paths above it used. A path's
        // first fault is said and the count goes on; a path below one
        // that faulted counts what that one did, so its fault follows
        // from it and is not said.
        let mut faulted: Array<Path> = Array::new();
        for index in indices(0..used.len()) {
            let (used_path, own) = used.read(world)[index];
            let fields: &[u32] = &world.path_node(used_path).fields;
            if faulted
                .read(world)
                .iter()
                .any(|above| fields.starts_with(&world.path_node(*above).fields))
            {
                continue;
            }
            let mut count = own;
            for &(above, their) in &used.read(world)[..index] {
                let above: &[u32] = &world.path_node(above).fields;
                if fields.starts_with(above) && above.len() < fields.len() {
                    count = their.sum(count);
                }
            }
            let mut hold = binder.hold;
            let mut type_ = binder.type_;
            if !fields.is_empty() {
                let read = (binder.type_, variable);
                let steps = at_path(inside, read, fields)
                    .await?
                    .map(|steps| Array::of(steps, world));
                let Some(steps) = steps else {
                    continue;
                };
                for step in indices(0..steps.len()) {
                    let step = steps.read(world)[step];
                    let own = hold_of(
                        inside.asked,
                        (step.type_, binder.context, step.mark, hold.under()),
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
                let path = world.use_path(binder.level, fields);
                let fault = world.site_fault(asked, site, Wrong::FrameMarkOutOfPlace { path });
                require(fault_met(fault), ()).await;
                faulted = faulted.with(used_path, world);
                continue;
            }
            let path = world.use_path(binder.level, fields);
            for &(_, flow) in closing
                .read(world)
                .iter()
                .filter(|(closed, _)| *closed == path)
            {
                counting.flow(
                    world,
                    &[Flow {
                        what: Flowing::Closed { path, hold },
                        ..flow
                    }],
                );
            }
            let met = match hold {
                Hold::Free => None,
                Hold::Ghost => count
                    .valued
                    .map(|site| fault(Usage::ErasedUsed, fields, site, None)),
                Hold::Linear | Hold::Tracked => {
                    if let (Hold::Linear, Some(site)) = (hold, count.copied) {
                        Some(fault(Usage::Copied, fields, site, None))
                    } else if let (Hold::Tracked, Some(site)) = (hold, count.runs) {
                        Some(fault(Usage::TokenWhereValueRuns, fields, site, None))
                    } else {
                        // Two uses on one path are met at the second. Branches
                        // that disagree meet where they do: a token one leaves
                        // leaves the meeting, where it is said; a value used
                        // once that a path ends without using is never used on
                        // it, which is said at its binder, unless a path uses
                        // it twice (`language/syntax.md`, Where paths meet).
                        let twice = |second: Site| {
                            fault(Usage::UsedTwice, fields, second, Some(count.first))
                        };
                        match (count.times, hold, count.second) {
                            (Times::One, _, _) => None,
                            (Times::Many, _, second) => Some(twice(second.unwrap_or(count.first))),
                            (Times::Disagree, Hold::Tracked, _) => {
                                let met = count.left.unwrap_or(count.first);
                                Some(fault(Usage::BranchesDisagree, fields, met, None))
                            }
                            (Times::Disagree, _, Some(second)) => Some(twice(second)),
                            (Times::Disagree, _, None) => {
                                Some(fault(Usage::NeverUsed, fields, bound_at, None))
                            }
                        }
                    }
                }
            };
            if let Some(met) = met {
                require(fault_met(met), ()).await;
                faulted = faulted.with(used_path, world);
            }
        }
        // An end never reached owes nothing it leaves unused, but the
        // value that ended the path.
        if counting.diverges && !binder.ends {
            continue;
        }
        // Each part held once that no use reaches: a part some use is
        // below is read for its fields. A part is its fields.
        let mut parts = Array::of([(Array::<u32>::new(), binder.hold)], world);
        while let Some(&(part, hold)) = parts.read(world).last() {
            parts = parts.prefix(parts.len() - 1);
            let fields: &[u32] = part.read(world);
            let used_fields = |path: Path| -> &[u32] { &world.path_node(path).fields };
            if used
                .read(world)
                .iter()
                .any(|(above, _)| fields.starts_with(used_fields(*above)))
            {
                continue;
            }
            let below = used.read(world).iter().any(|(path, _)| {
                let path = used_fields(*path);
                path.starts_with(fields) && path.len() > fields.len()
            });
            if !below {
                if hold.once() {
                    let never = fault(Usage::NeverUsed, fields, bound_at, None);
                    require(fault_met(never), ()).await;
                }
                continue;
            }
            let read = (binder.type_, variable);
            let all = fields_at_path(inside, read, fields)
                .await?
                .map(|all| Array::of(all, world));
            let Some(all) = all else {
                continue;
            };
            for field in indices(0..all.len()) {
                let step = all.read(world)[field];
                let own = hold_of(
                    inside.asked,
                    (step.type_, binder.context, step.mark, hold.under()),
                    world,
                )
                .await?;
                let below = part.with(field as u32, world);
                parts = parts.with((below, hold.field(own)), world);
            }
        }
    }
    Ok(counting)
}

/// Whether a value of `type_`, read in `context`, holds the mark of a
/// cell in the frame.
#[waits]
fn holds_mark<'w, 'b>(
    asked: Asked,
    (type_, context): (Value, Context),
    world: &'w World<'b>,
) -> Result<bool, Refusal> {
    let holds = ask(world.property(Property::Holds(Sought::Frame), type_, context, asked.clock))
        .await
        .map_err(|refusal| world.placed(asked, refusal))?;
    Ok(holds.0 != 0)
}

/// Refuses what a function written inside another uses of the
/// variables around it, where it runs (`language/syntax.md`, Functions,
/// LUS4004): each of them held otherwise than `ghost`, or, for the
/// function of a join point, held once.
#[waits]
pub(crate) fn captures<'w, 'b>(
    asked: Asked,
    (counting, join): (Counting, bool),
    world: &'w World<'b>,
) -> Result<(), Refusal> {
    let around = Array::of(around(asked, counting, world).await?, world);
    for at in indices(0..around.len()) {
        let (path, site, hold) = around.read(world)[at];
        let refused = match join {
            true => hold.once(),
            false => hold != Hold::Ghost,
        };
        if refused {
            let captured = world.site_fault(asked, site, Wrong::Captured { path, join });
            require(fault_met(captured), ()).await;
        }
    }
    Ok(())
}

/// Whether what `counting` used of the variables around `asked` runs
/// something: a use of one held once (rule 5 of Rules, a `match` whose
/// value nothing keeps).
#[waits]
pub(crate) fn runs_something<'w, 'b>(
    asked: Asked,
    counting: Counting,
    world: &'w World<'b>,
) -> Result<bool, Refusal> {
    let around = around(asked, counting, world).await?;
    Ok(around.iter().any(|(_, _, hold)| hold.once()))
}

/// Each variable bound in `asked`'s context that `counting` used: a path
/// of it, where it was first used, and how its binder holds it where
/// code runs.
#[waits]
fn around<'w, 'b>(
    asked: Asked,
    counting: Counting,
    world: &'w World<'b>,
) -> Result<Vec<(Path, Site, Hold)>, Refusal> {
    let depth = world.depth(asked.context);
    let mut seen: Array<u32> = Array::new();
    let mut around = Array::new();
    let counts = Array::of(world.counted(counting.counts), world);
    for at in indices(0..counts.len()) {
        let (path, count) = counts.read(world)[at];
        let level = world.path_node(path).level;
        if level >= depth || seen.read(world).contains(&level) {
            continue;
        }
        seen = seen.with(level, world);
        let index = depth - 1 - level;
        let Some(type_) = world.type_of(asked.context, index) else {
            continue;
        };
        let mark = world.mark_of(asked.context, index);
        let hold = hold_of(asked, (type_, asked.context, mark, Standing::Runs), world).await?;
        around = around.with((path, count.first, hold), world);
    }
    Ok(around.read(world).to_vec())
}

/// Refuses what a function written inside another captures that is not
/// objective (`language/syntax.md`, What no lambda captures, LUS4028):
/// each variable bound below `outer` that `mentions` names,
/// whose type `Capturable` does not hold of, read with no fact and then
/// with the facts of `asked`'s context. An erased function whose
/// `result` is objective under its binders captures anything.
#[waits]
pub(crate) fn objective_captures<'w, 'b>(
    asked: Asked,
    (mentions, outer, kind, result): (Mentions, u32, Kind, Value),
    world: &'w World<'b>,
) -> Result<(), Refusal> {
    let mentions = world.mentioned(mentions);
    if !mentions.iter().any(|(level, _)| *level < outer)
        || (kind == Kind::Erased && judged(asked, (Judgment::Objective, result), world).await?)
    {
        return Ok(());
    }
    let depth = world.depth(asked.context);
    for at in indices(0..mentions.len()) {
        let (level, site) = mentions[at];
        if level >= outer {
            continue;
        }
        let Some(type_) = world.type_of(asked.context, depth - 1 - level) else {
            continue;
        };
        if !judged(asked, (Judgment::Capturable, type_), world).await? {
            return Err(world.site_fault(
                asked,
                Site::Term(site),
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
#[waits]
fn judged<'w, 'b>(
    asked: Asked,
    (judgment, type_): (Judgment, Value),
    world: &'w World<'b>,
) -> Result<bool, Refusal> {
    let property = Property::Judgment(judgment);
    let alone = ask(world.property(property, type_, asked.context, asked.clock))
        .await
        .map_err(|refusal| world.placed(asked, refusal))?;
    if Judged::of_word(alone.0).holds() {
        return Ok(true);
    }
    let here = Here::new(world, asked).in_run(region().await);
    let reader = here.reader();
    let context = asked.context;
    let with_facts = {
        let facts = facts_in(reader, context)
            .await
            .map_err(|wrong| here.refuse(wrong))?;
        if facts.is_empty() {
            return Ok(false);
        }
        world.property_asked(PropertyAsked {
            property,
            type_,
            context: asked.context,
            clock: asked.clock,
            facts: world.store.values(&facts),
            standing: Standings::NONE,
            inside: None,
            matching: Matching::NONE,
        })
    };
    let with_facts = ask(with_facts)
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

/// How the value a `match` takes apart is held where it stands at
/// `standing`: by the class of its type, and the mark of its binder where
/// it is a variable.
#[waits]
pub(crate) fn scrutinee_hold<'w, 'b>(
    asked: Asked,
    (path, type_, standing): (Option<Path>, Value, Standing),
    world: &'w World<'b>,
) -> Result<Hold, Refusal> {
    let depth = world.depth(asked.context);
    let mark = path.and_then(|path| {
        let node = world.path_node(path);
        match node.fields.is_empty() && node.level < depth {
            true => world.mark_of(asked.context, depth - 1 - node.level),
            false => None,
        }
    });
    hold_of(asked, (type_, asked.context, mark, standing), world).await
}

/// What a `match` on a value held `hold`, the path `path` where it is
/// one, whose branches used `branches`, says of what it looks at (rule 5
/// of Rules): where it runs, on a value out of the program that is no
/// constant, and more than one constructor that can be built fits the
/// type taken apart, it is refused where its branches run something,
/// and its value flows as one that looks at nothing. A `match` on a
/// value that is no variable of the program, a key, a constant or what
/// is taken out of one (`constants.rs`), is decided in each copy of the
/// definition.
#[waits]
pub(crate) fn looks_at<'w, 'b>(
    asked: Asked,
    (taken, hold, path, branches, standing): (TakenApart, Hold, Option<Path>, Counting, Standing),
    world: &'w World<'b>,
) -> Result<Uses, Refusal> {
    let here = Here::new(world, asked).in_run(region().await);
    let constant = path_closed(world, here.region, (asked.clock, asked.context), path)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    if standing != Standing::Runs || constant || taken.constructor_count(world) < 2 {
        return Ok(Uses::default());
    }
    // A value in the program whose type keeps no tag is taken apart as one
    // out of it (`language/theory.md`, rule 5 of Rules).
    let no_tag = match hold {
        Hold::Ghost | Hold::Tracked => true,
        Hold::Free | Hold::Linear => !crate::features::properties::class::needs_tag(
            here.reader(),
            asked.clock,
            taken.former(),
        )
        .await
        .map_err(|wrong| here.refuse(wrong))?,
    };
    if !no_tag || fitting_built(asked, taken, world).await? < 2 {
        return Ok(Uses::default());
    }
    if runs_something(asked, branches, world).await? {
        return Err(world.fault(asked, Wrong::NothingToLookAt));
    }
    Ok(world.looks_at_nothing(asked.term))
}

/// The binders a branch closes: the fields it binds, each held as a
/// field of the value taken apart, and the hypotheses after them, which
/// are proofs.
#[waits]
pub(crate) fn branch_binders<'w, 'b>(
    asked: Asked,
    (constructor, parameters, (start, fields, context), hold): (
        Option<Global>,
        usize,
        (u32, usize, Context),
        Hold,
    ),
    world: &'w World<'b>,
) -> Result<(Array<Closing>, bool), Refusal> {
    let depth = world.depth(context);
    let mut ended = false;
    let declared = match constructor {
        Some(constructor) => crate::member_facts::whole_declaration_of(
            asked.clock,
            constructor,
            crate::member_facts::DeclarationPart::Signature,
            world,
        )
        .await?
        .map_err(|wrong| world.fault(asked, wrong))?,
        None => None,
    };
    let marks = constructor.map_or_else(Array::new, |_| {
        match declared.map(|(declared, source)| world.source(source).form(declared.type_())) {
            Some(Form::FunctionType { binders, .. }) => Array::of(
                (0..binders.len()).map(|index| binders.get(index).mark),
                world,
            ),
            _ => Array::new(),
        }
    });
    let mut binders = Array::new();
    for level in indices(start..depth) {
        let index = depth - 1 - level;
        let Some(type_) = world.type_of(context, index) else {
            continue;
        };
        let field = (level - start) as usize;
        let ends = !ended && never_built(asked, (type_, context), world).await?;
        ended |= ends;
        let hold = match field < fields {
            true => {
                let mark = marks.read(world).get(parameters + field).copied().flatten();
                let own = hold_of(asked, (type_, context, mark, hold.under()), world).await?;
                hold.field(own)
            }
            false => Hold::Ghost,
        };
        binders = binders.with(
            Closing {
                level,
                hold,
                type_,
                context,
                site: asked.term,
                node: None,
                ends,
            },
            world,
        );
    }
    Ok((binders, ended))
}

/// Whether `global`, of type `type_`, is a declared value whose written
/// mark holds it `ghost`: an erased constant.
#[waits]
fn declared_ghost<'w, 'b>(
    asked: Asked,
    (global, type_): (crate::values::Global, Value),
    world: &'w World<'b>,
) -> Result<bool, Refusal> {
    let declared = crate::member_facts::declaration_of(asked.clock, global, world)
        .await?
        .map_err(|wrong| world.fault(asked, wrong))?;
    let Some((
        luminus_terms::Declaration::External {
            mark: Some(mark), ..
        },
        _,
    )) = declared
    else {
        return Ok(false);
    };
    let hold = hold_of(
        asked,
        (type_, asked.context, Some(mark), Standing::Runs),
        world,
    )
    .await?;
    Ok(hold == Hold::Ghost)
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

/// A fault a rule met and went on past (`language/errors.md`, What a run
/// reports): required, so its refusal is a conflict of its own, said
/// where the fault stands, while the rule that met it goes on. The count
/// of uses says so each path's first fault: rustc's borrow checker
/// buffers each error it meets and checks the rest (`rustc_borrowck`,
/// `buffer_error`), and Lean logs an error and goes on
/// (`Lean.Elab.logException`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, PlacedNowhere)]
pub struct FaultMet(Handle<Fault>);

impl Question for FaultMet {
    type Answer = ();
    type Owner = crate::questions::Typing;
    const REQUIRED: bool = true;
}

/// The fault `refusal` carries, met and gone past.
pub(crate) fn fault_met(refusal: Refusal) -> FaultMet {
    FaultMet(
        refusal
            .data()
            .expect("a fault a rule goes past is one of the checker's"),
    )
}

/// The refusal a fault gone past is.
#[waits]
pub(crate) fn refused_met<'w, 'b>(question: FaultMet, _: &'w World<'b>) -> Result<(), Refusal> {
    Err(luminus_rules::refusal(question.0))
}

/// Each fault of `met`, gone past where it was met (`FaultMet`).
#[waits]
fn gone_past<'w, 'b>(met: Array<Refusal>, world: &'w World<'b>) {
    for at in indices(0..met.len()) {
        require(fault_met(met.read(world)[at]), ()).await;
    }
}

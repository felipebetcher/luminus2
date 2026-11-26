//! The search's language (`scratchpad/proof/search/holes.ml`, "the
//! language"), as a language of the engine: its values, the questions,
//! actions, choices and facts its codes are, its equation, and the rules
//! of a program, each a run of `read.rs` interpreted.
//!
//! The codes are the search's: 10, 11 and 12 the blocks' questions; 30,
//! 50, 51 and 54 to 57 choices of stage 1, 52 and 53 of stage 2, held to
//! the end of their frame, 58 and 59 of stage 3, each a choice for the
//! hole its first argument is, 54 to 57 and 59 standing at that hole's
//! place; 60 to 69 actions; every other code a
//! question, 25, 26 and 40 to 49 assuming 0 of themselves, 70 to 79
//! answering a number and no value, two answers one only where they are
//! one, 80 to 89 standing at their code. Fact `f` is
//! block `f / 10`'s, and by its last digit rises over the atoms 0 to 9,
//! final at 9 (0 to 4), is told once (5 to 7), or is read whole, the
//! greatest from 0 (8, 9).
//!
//! `Engine.v` lets every task act, and so does the search: a question's
//! rule here acts with `Acting::raw`.
//!
//! Time: each verb of a run is one call of the engine, and binding a
//! name one push; reading a name walks the names bound before it in the
//! rule, a few. Ordering two values renders both, O(their size).

use std::cmp::Ordering;

use luminus_rules::{
    Acting, Choice, ContentOrder, Contents, Datum, DecidedHole, Description, Descriptions, Erased,
    Fact, Fallback, Hole, Identity, Kept, Lattice, NothingIn, Place, Placed, Question, ReadWhole,
    Refusal, Rules, Runs, Shape, Single, Solution, Stage, Total, Until, ask, at_least, attempt,
    bound, contents, decide, final_value, head, hole, known_by, owned, post, refusal, require,
    settled, tell, tells, waits, whole_value,
};
use luminus_structures::{Arena, Handle, Interned};

use super::read::{Condition, Pattern, Program, Run, Term as Written, Value as Computed};

// ------------------------------------------------------------ values

/// A value of the language: an atom held in place, or a term interned in
/// the world. Equal values are one datum: a head over no parts is its
/// atom, and every term is interned.
#[derive(Clone, Copy, Debug, Datum, Identity)]
pub struct Value {
    atom: u32,
    term: Option<Handle<Term>>,
}

/// A term that is not an atom (`holes.ml`, `term`).
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Term {
    /// A head over one part or more.
    Node(u32, Box<[Value]>),
    Hole(Hole),
    Next(Value),
    Through(Box<[Value]>),
    Loop(u32),
    /// A value whose head waits on a hole.
    Select(Value),
    Wrap(Value),
    Checked(u32),
    Asking(u32),
    Whole(u32, Value),
    Settled(Value),
    Rounding(u32),
}

const NAT: u32 = 3;
const BOOL: u32 = 4;

impl Value {
    pub const fn atom(number: u32) -> Value {
        Value {
            atom: number,
            term: None,
        }
    }

    fn atom_number(self) -> Option<u32> {
        self.term.is_none().then_some(self.atom)
    }

    /// The hole the value is, where it is one.
    fn as_hole(self, world: &World) -> Option<Hole> {
        match world.term(self) {
            Some(Term::Hole(hole)) => Some(*hole),
            _ => None,
        }
    }

    /// Its head as an atom; a value no head takes apart as it is
    /// (`holes.ml`, `head_value`).
    fn head_value(self, world: &World) -> Value {
        match world.term(self) {
            Some(Term::Node(head, _)) => Value::atom(*head),
            _ => self,
        }
    }

    /// Its parts, where it is a head over parts.
    fn parts(self, world: &World) -> Vec<Value> {
        match world.term(self) {
            Some(Term::Node(_, parts)) => parts.to_vec(),
            _ => Vec::new(),
        }
    }

    /// The number it is to the equation: an atom's, and `next(v)` one
    /// more than `v`.
    fn number(self, world: &World) -> Option<u32> {
        match (self.atom_number(), world.term(self)) {
            (Some(n), _) => Some(n),
            (None, Some(Term::Next(inner))) => inner.number(world).map(|n| n + 1),
            _ => None,
        }
    }

    /// How the value is written by the search (`holes.ml`, `content`),
    /// with each hole a `?`, and the holes in order: the language's order
    /// of values reads the text, and a hole by the engine's order.
    fn written(self, terms: &Interned<Term>, text: &mut String, holes: &mut Vec<Hole>) {
        let Some(term) = self.term else {
            text.push_str(&self.atom.to_string());
            return;
        };
        let all = |name: &str, values: &[Value], text: &mut String, holes: &mut Vec<Hole>| {
            text.push('(');
            text.push_str(name);
            for value in values {
                text.push(' ');
                value.written(terms, text, holes);
            }
            text.push(')');
        };
        match terms.get(term) {
            Term::Node(head, parts) => {
                text.push('(');
                text.push_str(&head.to_string());
                for part in parts.iter() {
                    text.push(' ');
                    part.written(terms, text, holes);
                }
                text.push(')');
            }
            Term::Hole(hole) => {
                text.push('?');
                holes.push(*hole);
            }
            Term::Next(inner) => all("next", &[*inner], text, holes),
            Term::Through(values) => all("thr", values, text, holes),
            Term::Loop(k) => text.push_str(&format!("(loop {k})")),
            Term::Select(inner) => all("sel", &[*inner], text, holes),
            Term::Wrap(inner) => all("wrap", &[*inner], text, holes),
            Term::Checked(k) => text.push_str(&format!("(checked {k})")),
            Term::Asking(k) => text.push_str(&format!("(asking {k})")),
            Term::Whole(k, inner) => {
                text.push_str(&format!("(whole {k} "));
                inner.written(terms, text, holes);
                text.push(')');
            }
            Term::Settled(inner) => all("settled", &[*inner], text, holes),
            Term::Rounding(k) => text.push_str(&format!("(rounding {k})")),
        }
    }
}

/// The store of terms a world names to the order by structure.
fn terms_of<'c>(contents: &'c Contents<'_>) -> &'c Interned<Term> {
    contents
        .store(std::any::TypeId::of::<Handle<Term>>())
        .and_then(|store| store.downcast_ref::<Interned<Term>>())
        .expect("the world names its terms (`contents!`)")
}

/// Two values by the text the search writes them with (`holes.ml`,
/// `before`), a hole by the engine's order of holes where it stands: a
/// hole is written by its name, which that order reads (`Opening`), so
/// the first place the two texts differ decides, a hole's name or a
/// character.
fn compare_written(one: &[Value], other: &[Value], contents: &Contents<'_>) -> Ordering {
    let terms = terms_of(contents);
    let render = |values: &[Value]| {
        let (mut text, mut holes) = (String::new(), Vec::new());
        for value in values {
            text.push(' ');
            value.written(terms, &mut text, &mut holes);
        }
        (text, holes)
    };
    let (one_text, one_holes) = render(one);
    let (other_text, other_holes) = render(other);
    // A `?` is written for a hole alone, so the two texts agree up to a
    // hole where they have one each, the `n`-th of each.
    let mut holes = 0;
    for (a, b) in one_text.bytes().zip(other_text.bytes()) {
        let order = if a == b'?' && b == b'?' {
            let order = one_holes[holes].content_cmp(&other_holes[holes], contents);
            holes += 1;
            order
        } else {
            a.cmp(&b)
        };
        if order != Ordering::Equal {
            return order;
        }
    }
    one_text.len().cmp(&other_text.len())
}

impl ContentOrder for Value {
    fn content_cmp(&self, other: &Self, contents: &Contents<'_>) -> Ordering {
        if self == other {
            return Ordering::Equal;
        }
        compare_written(&[*self], &[*other], contents)
    }
}

/// What a code is posed over: its arguments, interned.
pub type Arguments = Handle<Box<[Value]>>;

fn compare_arguments(one: Arguments, other: Arguments, contents: &Contents<'_>) -> Ordering {
    let store = contents
        .store(std::any::TypeId::of::<Arguments>())
        .and_then(|store| store.downcast_ref::<Interned<Box<[Value]>>>())
        .expect("the world names its arguments (`contents!`)");
    compare_written(store.get(one), store.get(other), contents)
}

// ------------------------------------------------------------ the world

/// What a name of a rule stands for (`holes.ml`, `bound`).
#[derive(Clone, Debug)]
pub enum Bound {
    Value(Value),
    List(Box<[Bound]>),
    Result(Result<Value, Refusal>),
    Decided(DecidedHole),
    /// The stage a rule's run reads by (`holes.ml`, `%stage`).
    Until(Until),
}

/// A name bound, and the names bound before it.
#[derive(Debug)]
pub struct Binding {
    name: Box<str>,
    bound: Bound,
    before: Names,
}

/// The names a run reads: a list kept in the world, each push one.
pub type Names = Option<Handle<Binding>>;

/// A pair the equation has still to take as one, and the rest.
#[derive(Debug)]
pub struct Pending {
    one: Value,
    other: Value,
    rest: Option<Handle<Pending>>,
}

/// What the rules of one program share: the program, and the stores of
/// what they build, which only grow.
pub struct World {
    kept: Kept,
    program: Program,
    /// Whether block `b`'s rule opens its try as its first step.
    tries: [bool; 3],
    terms: Interned<Term>,
    arguments: Interned<Box<[Value]>>,
    openings: Interned<Opening>,
    names: Arena<Binding>,
    errors: Arena<Error>,
    pending: Arena<Pending>,
}

contents!(World: terms, arguments, openings);

impl Runs for World {
    type State = ();
    fn kept(&self) -> &Kept {
        &self.kept
    }
    fn stores(&self) -> &dyn luminus_structures::Stores {
        self
    }
    fn starting(&self) {}
    fn spent(&self, (): ()) -> Refusal {
        refusal(Value::atom(77))
    }
    /// A root of a refused block, kept, its handle the refusal: a test
    /// reads one back from the block's verdict (`error`), and all of them
    /// once the run is over (`into_errors`).
    fn fault(&self, conflict: luminus_rules::Conflict<'_>) -> Refusal {
        use luminus_rules::Met;
        let met = match conflict.met {
            Met::Clash(owned) => Kind::Clash(
                owned
                    .form::<Rising>()
                    .map(|Rising(f)| f)
                    .or_else(|| owned.form::<Once>().map(|Once(f)| f))
                    .or_else(|| owned.form::<Gathered>().map(|Gathered(f)| f))
                    .expect("a fact of the language"),
            ),
            Met::Unequal { .. } => Kind::Unequal,
            Met::Unmet {
                question,
                required,
                given,
            } => {
                // The answers of the question required, handed back as the
                // kind it answers: a number for 70 to 79, else a value.
                let numbered = question.read::<Counted>().is_some();
                let answered = |answer: luminus_rules::Erased| {
                    if numbered {
                        answer.read::<Number>().is_some()
                    } else {
                        answer.read::<Value>().is_some()
                    }
                };
                let given_answered = match given {
                    Ok(given) => answered(given),
                    Err(_) => true,
                };
                assert!(
                    answered(required) && given_answered,
                    "an unmet answer handed back as another kind than its question answers"
                );
                Kind::Unmet
            }
            Met::Cycle(_) => Kind::Cycle,
            Met::Stuck(_) => Kind::Stuck,
            Met::Unanswered { action, .. } => Kind::Unanswered(
                action
                    .action::<Posted>()
                    .map(|c| c.code)
                    .or_else(|| action.action::<Chosen>().map(|c| c.code))
                    .or_else(|| action.action::<Held>().map(|c| c.code))
                    .or_else(|| action.action::<Later>().map(|c| c.code))
                    .expect("an action of the language"),
            ),
            Met::GivenUp => Kind::GivenUp,
        };
        let mut places: Vec<u32> = conflict
            .places
            .iter()
            .map(|place| place.statement)
            .collect();
        places.sort_unstable();
        places.dedup();
        refusal(self.errors.push(Error { met, places }))
    }
}

/// What a refused block's error met (`Met`), as the model writes it.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Kind {
    Clash(u32),
    Unequal,
    Unmet,
    Cycle,
    Stuck,
    /// A choice, by its code.
    Unanswered(u32),
    GivenUp,
}

/// A refused block's error: what it met, and the statements of the
/// places it comes from.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Error {
    pub met: Kind,
    pub places: Vec<u32>,
}

impl World {
    /// Every error the world was told, once its run is over.
    pub fn into_errors(self) -> Vec<Error> {
        self.errors.into_values()
    }

    /// The error a block was refused with, where its refusal is one.
    pub fn error(&self, refusal: Refusal) -> Option<&Error> {
        refusal
            .data::<Handle<Error>>()
            .map(|handle| self.errors.get(handle))
    }
}

impl World {
    pub fn new(program: Program) -> World {
        let tries = std::array::from_fn(|block| {
            program
                .rules
                .iter()
                .any(|rule| rule.code == 10 + block as u32 && matches!(rule.run, Run::Try(_)))
        });
        World {
            kept: Kept::new(),
            program,
            tries,
            terms: Interned::new(),
            arguments: Interned::new(),
            openings: Interned::new(),
            names: Arena::new(),
            errors: Arena::new(),
            pending: Arena::new(),
        }
    }

    fn term(&self, value: Value) -> Option<&Term> {
        value.term.map(|term| self.terms.get(term))
    }

    /// The value of `term`, as the search interns it: a head over no
    /// parts is its atom, and `sel(y)` is Nat where `y` is Bool, `next(4)`
    /// where `y` is 5, and Bool where `y` is any other head.
    pub fn value(&self, term: Term) -> Value {
        match term {
            Term::Node(head, parts) if parts.is_empty() => Value::atom(head),
            Term::Select(inner) => match (inner.atom_number(), self.term(inner)) {
                (Some(BOOL), _) => Value::atom(NAT),
                (Some(5), _) => self.interned(Term::Next(Value::atom(4))),
                (Some(_), _) | (None, Some(Term::Node(..))) => Value::atom(BOOL),
                _ => self.interned(Term::Select(inner)),
            },
            term => self.interned(term),
        }
    }

    fn interned(&self, term: Term) -> Value {
        Value {
            atom: 0,
            term: Some(self.terms.intern(term)),
        }
    }

    fn arguments(&self, values: Vec<Value>) -> Arguments {
        self.arguments.intern(values.into_boxed_slice())
    }

    /// A value the model writes, where it holds no hole: the model names
    /// a hole by what its maker said, which a test reads otherwise.
    pub fn written(&self, term: &Written) -> Option<Value> {
        let all = |terms: &[Written]| {
            terms
                .iter()
                .map(|t| self.written(t))
                .collect::<Option<Vec<_>>>()
        };
        Some(match term {
            Written::Atom(n) => Value::atom(*n),
            Written::Node(head, parts) => self.value(Term::Node(*head, all(parts)?.into())),
            Written::Next(inner) => self.value(Term::Next(self.written(inner)?)),
            Written::Through(parts) => self.value(Term::Through(all(parts)?.into())),
            Written::Loop(k) => self.value(Term::Loop(*k)),
            Written::Select(inner) => self.value(Term::Select(self.written(inner)?)),
            Written::Wrap(inner) => self.value(Term::Wrap(self.written(inner)?)),
            Written::Checked(k) => self.value(Term::Checked(*k)),
            Written::Asking(k) => self.value(Term::Asking(*k)),
            Written::Whole(k, inner) => self.value(Term::Whole(*k, self.written(inner)?)),
            Written::Settled(inner) => self.value(Term::Settled(self.written(inner)?)),
            Written::Rounding(k) => self.value(Term::Rounding(*k)),
            Written::Hole(_) => return None,
        })
    }

    /// The names `before` with `pattern` bound to `bound`.
    fn bind(&self, before: Names, pattern: &Pattern, bound: Bound) -> Names {
        match pattern {
            Pattern::Nothing => before,
            Pattern::Name(name) => Some(self.names.push(Binding {
                name: name.as_str().into(),
                bound,
                before,
            })),
            Pattern::Items(patterns) => {
                let items: &[Bound] = match &bound {
                    Bound::List(items) => items,
                    _ => panic!("a list pattern of no list"),
                };
                patterns
                    .iter()
                    .enumerate()
                    .fold(before, |names, (i, pattern)| {
                        let item = items
                            .get(i)
                            .cloned()
                            .unwrap_or(Bound::Value(Value::atom(0)));
                        self.bind(names, pattern, item)
                    })
            }
        }
    }

    fn lookup(&self, names: Names, name: &str) -> Bound {
        self.found(names, name)
            .unwrap_or_else(|| panic!("the name `{name}` is bound by no pattern"))
    }

    fn found(&self, names: Names, name: &str) -> Option<Bound> {
        let mut at = names;
        while let Some(handle) = at {
            let binding = self.names.get(handle);
            if &*binding.name == name {
                return Some(binding.bound.clone());
            }
            at = binding.before;
        }
        None
    }

    /// The stage the run of `names` reads by: its choice's, where its rule
    /// is a choice's; else after every choice (`holes.ml`, `%stage`).
    fn reads_by(&self, names: Names) -> Until {
        match self.found(names, STAGE_NAME) {
            Some(Bound::Until(until)) => until,
            _ => Until::EveryChoice,
        }
    }

    /// What `computed` is, the names `names` bound.
    fn compute(&self, names: Names, computed: &Computed) -> Bound {
        let value = |c: &Computed| self.value_of(names, c);
        let values = |cs: &[Computed]| cs.iter().map(value).collect::<Vec<_>>().into_boxed_slice();
        Bound::Value(match computed {
            Computed::Atom(n) => Value::atom(*n),
            Computed::Name(name) => return self.lookup(names, name),
            Computed::Node(head, parts) => self.value(Term::Node(*head, values(parts))),
            Computed::Nest { times, head, inner } => (0..*times).fold(value(inner), |v, _| {
                self.value(Term::Node(*head, Box::new([v])))
            }),
            Computed::Next(inner) => self.value(Term::Next(value(inner))),
            Computed::Through(parts) => self.value(Term::Through(values(parts))),
            Computed::Loop(k) => self.value(Term::Loop(*k)),
            Computed::Select(inner) => self.value(Term::Select(value(inner))),
            Computed::Wrap(inner) => self.value(Term::Wrap(value(inner))),
            Computed::Checked(k) => self.value(Term::Checked(*k)),
            Computed::Asking(k) => self.value(Term::Asking(*k)),
            Computed::Whole(k, inner) => self.value(Term::Whole(*k, value(inner))),
            Computed::Settled(inner) => self.value(Term::Settled(value(inner))),
            Computed::Rounding(k) => self.value(Term::Rounding(*k)),
            Computed::List(items) => {
                return Bound::List(items.iter().map(|c| self.compute(names, c)).collect());
            }
            Computed::Item(list, index) => match self.compute(names, list) {
                Bound::List(items) => return items[*index as usize].clone(),
                other => panic!("an item of no list: {other:?}"),
            },
            Computed::Length(list) => match self.compute(names, list) {
                Bound::List(items) => Value::atom(items.len() as u32),
                other => panic!("the length of no list: {other:?}"),
            },
            Computed::Decided(decided) => match self.compute(names, decided) {
                Bound::Decided(hole) => self.value(Term::Hole(hole.hole())),
                other => panic!("the hole of no decided hole: {other:?}"),
            },
        })
    }

    fn value_of(&self, names: Names, computed: &Computed) -> Value {
        match self.compute(names, computed) {
            Bound::Value(value) => value,
            other => panic!("a value where {other:?} is"),
        }
    }

    fn values_of(&self, names: Names, computed: &Computed) -> Vec<Value> {
        match self.compute(names, computed) {
            Bound::List(items) => items
                .iter()
                .map(|item| match item {
                    Bound::Value(value) => *value,
                    other => panic!("a value where {other:?} is"),
                })
                .collect(),
            other => panic!("a list where {other:?} is"),
        }
    }

    fn hole_of(&self, names: Names, computed: &Computed) -> Hole {
        let value = self.value_of(names, computed);
        value
            .as_hole(self)
            .unwrap_or_else(|| panic!("a hole where {value:?} is"))
    }

    fn decided_of(&self, names: Names, computed: &Computed) -> DecidedHole {
        match self.compute(names, computed) {
            Bound::Decided(hole) => hole,
            other => panic!("a decided hole where {other:?} is"),
        }
    }

    fn holds(&self, names: Names, condition: &Condition) -> bool {
        match condition {
            Condition::Equal(one, other) => {
                self.value_of(names, one) == self.value_of(names, other)
            }
            Condition::IsHole(value) => self.value_of(names, value).as_hole(self).is_some(),
        }
    }

    fn rule(&self, code: u32) -> Option<&super::read::Rule> {
        self.program.rules.iter().find(|rule| rule.code == code)
    }
}

// ------------------------------------------------------------ what is posed

/// A question of a code over arguments.
#[derive(Clone, Copy, Debug, Datum, Identity)]
pub struct Asked {
    code: u32,
    arguments: Arguments,
}

impl Question for Asked {
    type Answer = Value;
    /// Two answers in no order: the greatest atom (`holes.ml`,
    /// `answer_join`), or the one where both are one value.
    fn join(self, one: Value, other: Value) -> Option<Value> {
        match (one.atom_number(), other.atom_number()) {
            (Some(a), Some(b)) => Some(Value::atom(a.max(b))),
            _ => (one == other).then_some(one),
        }
    }
    fn assumption(self) -> Option<Value> {
        matches!(self.code, 25 | 26 | 40..=49).then_some(Value::atom(0))
    }
}

/// Questions 80 to 89 stand at their code, as a question about a node of
/// the source does (`holes.ml`, `place_of_question`); every other question
/// at no place.
impl Placed<World> for Asked {
    fn place(self, _: &World, _: Descriptions<'_>) -> Option<Place> {
        if (80..90).contains(&self.code) {
            place_of(self.code)
        } else {
            None
        }
    }
}

/// A question of codes 70 to 79, whose answer is a `Number`, no value of
/// the language's solution: a conflict that hands its answer back shows
/// the kind it is handed back as.
#[derive(Clone, Copy, Debug, Datum, Identity)]
pub struct Counted {
    code: u32,
    arguments: Arguments,
}

/// What a question of codes 70 to 79 answers.
#[derive(Clone, Copy, Debug, Datum, Identity)]
pub struct Number(pub u32);

impl Question for Counted {
    type Answer = Number;
    /// Two answers in no order, which join only where they are one
    /// (`holes.ml`, `answer_join`): a requirement answered otherwise is a
    /// conflict.
    fn join(self, Number(one): Number, Number(other): Number) -> Option<Number> {
        (one == other).then_some(Number(one))
    }
}

impl Placed<World> for Counted {
    fn place(self, _: &World, _: Descriptions<'_>) -> Option<Place> {
        None
    }
}

/// The question of block `b`, whose rule runs in the block's group and
/// opens no try.
#[derive(Clone, Copy, Debug, Datum, Identity)]
pub struct Block(pub u32);

impl Question for Block {
    type Answer = Value;
}

impl Placed<World> for Block {
    fn place(self, _: &World, _: Descriptions<'_>) -> Option<Place> {
        None
    }
}

/// The question of block `b`, whose rule opens its try as its first
/// step, where the block's facts are told: every fact is named by it.
#[derive(Clone, Copy, Debug, Datum, Identity)]
pub struct Tried(pub u32);

impl Question for Tried {
    type Answer = Value;
    const BLOCK: bool = true;
}

impl Placed<World> for Tried {
    fn place(self, _: &World, _: Descriptions<'_>) -> Option<Place> {
        None
    }
}

/// Where a choice or an action stands (`holes.ml`, `place_of_action`):
/// 54 to 57 and 59 at the place of the hole they are for, its maker's
/// code; every other at its code.
fn choice_place(
    code: u32,
    arguments: Arguments,
    world: &World,
    descriptions: Descriptions<'_>,
) -> Option<Place> {
    if (54..=57).contains(&code) || code == 59 {
        let opened = world
            .arguments
            .get(arguments)
            .first()
            .and_then(|first| first.as_hole(world))
            .and_then(|hole| descriptions.of::<Opened>(hole));
        if let Some(Opened(opening)) = opened
            && let Opening::Made { code: maker, .. } = world.openings.get(opening)
        {
            return place_of(*maker);
        }
    }
    place_of(code)
}

/// Where a run of the code stands: its statement (`holes.ml`,
/// `place_of_action`).
fn place_of(code: u32) -> Option<Place> {
    Some(Place {
        statement: code,
        node: 0,
        within: 0,
    })
}

macro_rules! posted {
    ($($(#[$doc:meta])* $name:ident),*) => {$(
        $(#[$doc])*
        #[derive(Clone, Copy, Debug, Datum, Identity)]
        pub struct $name {
            code: u32,
            arguments: Arguments,
        }
        impl luminus_rules::Action for $name {}
        impl Placed<World> for $name {
            fn place(self, world: &World, descriptions: Descriptions<'_>) -> Option<Place> {
                choice_place(self.code, self.arguments, world, descriptions)
            }
        }
        impl $name {
            /// Its first argument, where it is a hole: the hole a choice
            /// is for (`holes.ml`, `choice_hole`).
            #[allow(dead_code, reason = "the posted actions name no hole")]
            fn first_hole(self, world: &World) -> Option<Hole> {
                world.arguments.get(self.arguments).first()?.as_hole(world)
            }
        }
        /// By code, then by the text of the arguments (`action_before`).
        impl ContentOrder for $name {
            fn content_cmp(&self, other: &Self, contents: &Contents<'_>) -> Ordering {
                self.code
                    .cmp(&other.code)
                    .then_with(|| compare_arguments(self.arguments, other.arguments, contents))
            }
        }
    )*};
}

posted!(
    /// An action of the first stage: 60 to 69.
    Posted,
    /// A choice of stage 2: 30, 50, 51 and 54 to 57.
    Chosen,
    /// A choice of stage 4 held to the end of its frame: 52 and 53.
    Held,
    /// A choice of stage 6: 58 and 59.
    Later
);

impl Choice<World> for Chosen {
    const STAGE: Stage = Stage(2);
    fn hole(self, world: &World) -> Option<Hole> {
        self.first_hole(world)
    }
}
impl Choice<World> for Held {
    const STAGE: Stage = Stage(4);
    const HOLDS_TO_END: bool = true;
    fn hole(self, world: &World) -> Option<Hole> {
        self.first_hole(world)
    }
}
impl Choice<World> for Later {
    const STAGE: Stage = Stage(6);
    fn hole(self, world: &World) -> Option<Hole> {
        self.first_hole(world)
    }
}

/// The stages 1, 3 and 5 a frame names (`known-by` 91, 93 and 95), each a
/// kind of its own between the kinds of choice.
pub struct StageOne;
pub struct StageThree;
pub struct StageFive;
impl Fallback for StageOne {
    const STAGE: Stage = Stage(1);
}
impl Fallback for StageThree {
    const STAGE: Stage = Stage(3);
}
impl Fallback for StageFive {
    const STAGE: Stage = Stage(5);
}

/// The stage a frame of `code` names.
fn frame_stage(code: u32) -> Until {
    match code {
        91 => Until::fallback::<StageOne>(),
        93 => Until::fallback::<StageThree>(),
        95 => Until::fallback::<StageFive>(),
        _ => panic!("a frame names the code of a stage, 91, 93 or 95, not {code}"),
    }
}

/// The stage the rule of `code` on `arguments` reads by: the choice it
/// is, where it is one; else after every choice.
fn rule_stage(code: u32, arguments: Arguments) -> Until {
    match code {
        30 | 50 | 51 | 54..=57 => Until::choice(Chosen { code, arguments }),
        52 | 53 => Until::choice(Held { code, arguments }),
        58 | 59 => Until::choice(Later { code, arguments }),
        _ => Until::EveryChoice,
    }
}

/// The name a rule's stage is bound to, which no program writes.
const STAGE_NAME: &str = "%stage";

fn is_action(code: u32) -> bool {
    code == 30 || (50..70).contains(&code)
}

// ------------------------------------------------------------ facts

/// A fact rising over the atoms 0 to 9, final at 9: 0 to 4.
#[derive(Clone, Copy, Debug, Datum, Identity, ContentOrder)]
pub struct Rising(pub u32);
/// A fact told once: 5 to 7.
#[derive(Clone, Copy, Debug, Datum, Identity, ContentOrder)]
pub struct Once(pub u32);
/// A fact read whole, the greatest from 0: 8 and 9.
#[derive(Clone, Copy, Debug, Datum, Identity, ContentOrder)]
pub struct Gathered(pub u32);

/// What a rising fact holds.
#[derive(Clone, Copy, Debug, Datum, Identity)]
pub struct Level(pub Value);
/// What a fact read whole holds.
#[derive(Clone, Copy, Debug, Datum, Identity)]
pub struct Most(pub Value);

impl Fact for Rising {
    type Holds = Level;
}
impl Fact for Once {
    type Holds = Single<Value>;
}
impl Fact for Gathered {
    type Holds = Most;
    type Read = ReadWhole;
}

impl Lattice<World> for Level {
    fn join(self, other: Self, _: &World) -> Option<Self> {
        match (self.0.atom_number(), other.0.atom_number()) {
            (Some(a), Some(b)) if a <= 9 && b <= 9 => Some(Level(Value::atom(a.max(b)))),
            _ => (self == other).then_some(self),
        }
    }
    fn is_final(self, _: &World) -> bool {
        self.0 == Value::atom(9)
    }
    fn with_values(self, _: &World, each: &mut dyn FnMut(Erased) -> Erased) -> Self {
        Level(each(Erased::of(self.0)).read().expect("a value given back"))
    }
}

impl Total<World> for Most {
    fn least() -> Self {
        Most(Value::atom(0))
    }
    fn union(self, other: Self, _: &World) -> Self {
        match (self.0.atom_number(), other.0.atom_number()) {
            (Some(a), Some(b)) => Most(Value::atom(a.max(b))),
            _ => panic!("a fact read whole told a value that is no atom"),
        }
    }
    fn with_values(self, _: &World, each: &mut dyn FnMut(Erased) -> Erased) -> Self {
        Most(each(Erased::of(self.0)).read().expect("a value given back"))
    }
}

/// The number of the fact `owned`, of whichever kind.
pub fn fact_number(owned: luminus_rules::Owned) -> Option<u32> {
    owned
        .form::<Rising>()
        .map(|Rising(f)| f)
        .or_else(|| owned.form::<Once>().map(|Once(f)| f))
        .or_else(|| owned.form::<Gathered>().map(|Gathered(f)| f))
}

/// The value fact `fact` holds, of its kind.
pub fn fact_value(
    owned: luminus_rules::Owned,
    value: luminus_rules::Erased,
) -> Option<(u32, Value)> {
    if let Some(Rising(f)) = owned.form::<Rising>() {
        return value.read::<Level>().map(|Level(v)| (f, v));
    }
    if let Some(Once(f)) = owned.form::<Once>() {
        return value.read::<Single<Value>>().map(|Single(v)| (f, v));
    }
    if let Some(Gathered(f)) = owned.form::<Gathered>() {
        return value.read::<Most>().map(|Most(v)| (f, v));
    }
    None
}

// ------------------------------------------------------------ holes

/// What a maker said a hole is: a code over arguments, or a part of a
/// hole's imitation.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Opening {
    Made { code: u32, arguments: Arguments },
    Part { of: Hole, head: u32, index: u32 },
}

/// The description of a hole that is not decided.
#[derive(Clone, Copy, Debug, Datum, Identity)]
pub struct Opened(pub Handle<Opening>);

/// The description of a decided hole: code 103 over its arguments.
#[derive(Clone, Copy, Debug, Datum, Identity)]
pub struct DecidedBy(pub Arguments);

/// As the search writes a hole (`holes.ml`, `hole_text`): a part `(…)`
/// before a hole a maker made, which is written by its block's digit.
impl ContentOrder for Opening {
    fn content_cmp(&self, other: &Self, contents: &Contents<'_>) -> Ordering {
        match (self, other) {
            (
                Opening::Part { of, head, index },
                Opening::Part {
                    of: o,
                    head: h,
                    index: i,
                },
            ) => of
                .content_cmp(o, contents)
                .then(head.cmp(h))
                .then(index.cmp(i)),
            (Opening::Part { .. }, Opening::Made { .. }) => Ordering::Less,
            (Opening::Made { .. }, Opening::Part { .. }) => Ordering::Greater,
            (
                Opening::Made { code, arguments },
                Opening::Made {
                    code: c,
                    arguments: a,
                },
            ) => code
                .to_string()
                .cmp(&c.to_string())
                .then_with(|| compare_arguments(*arguments, *a, contents)),
        }
    }
}

impl ContentOrder for Opened {
    fn content_cmp(&self, other: &Self, contents: &Contents<'_>) -> Ordering {
        self.0.content_cmp(&other.0, contents)
    }
}

impl ContentOrder for DecidedBy {
    fn content_cmp(&self, other: &Self, contents: &Contents<'_>) -> Ordering {
        compare_arguments(self.0, other.0, contents)
    }
}

impl Description<World> for Opened {
    type Made = Hole;
    fn place(self, _: &World) -> Option<Place> {
        None
    }
}

impl Description<World> for DecidedBy {
    type Made = DecidedHole;
    fn place(self, _: &World) -> Option<Place> {
        None
    }
}

impl Solution<World> for Value {
    type Head = u32;
    type Described = Opened;
    fn hole(hole: Hole, world: &World) -> Self {
        world.value(Term::Hole(hole))
    }
    fn shape(self, world: &World, parts: &mut Vec<Self>) -> Shape<u32> {
        if let Some(atom) = self.atom_number() {
            return Shape::Head(atom);
        }
        match world.term(self).expect("a term") {
            Term::Node(head, own) => {
                parts.extend_from_slice(own);
                Shape::Head(*head)
            }
            Term::Hole(hole) => Shape::Hole(*hole),
            Term::Select(_) => Shape::Waits,
            _ => Shape::Other,
        }
    }
    fn with_parts(head: u32, parts: &[Self], world: &World) -> Self {
        world.value(Term::Node(head, parts.into()))
    }
    /// A head from 1000 holds, in its last digit, what the equation reads
    /// beside its parts and ignores (`holes.ml`, `head_key`).
    fn key(head: u32, _: &World) -> u32 {
        head_key(head)
    }
    fn depth(self, world: &World) -> u32 {
        match world.term(self) {
            Some(Term::Node(_, parts)) => {
                1 + parts.iter().map(|p| p.depth(world)).max().unwrap_or(0)
            }
            _ => 0,
        }
    }
    fn part(
        of: Hole,
        head: u32,
        index: u32,
        _: &[Hole],
        world: &World,
        _: Descriptions<'_>,
    ) -> Opened {
        Opened(world.openings.intern(Opening::Part { of, head, index }))
    }
}

// ------------------------------------------------------------ the equation

/// What two heads of one key share (`holes.ml`, `head_key`).
fn head_key(head: u32) -> u32 {
    if head >= 1000 { head - head % 10 } else { head }
}

/// The language's equation of two values (`holes.ml`, `equation`): the
/// pairs still to take as one, the first first.
#[waits]
fn equation<'w>(one: Value, other: Value, acting: Acting, world: &'w World) -> Result<(), Refusal> {
    let first = world.pending.push(Pending {
        one,
        other,
        rest: None,
    });
    equate(world, acting, Some(first)).await
}

fn pushed(
    world: &World,
    one: Value,
    other: Value,
    rest: Option<Handle<Pending>>,
) -> Option<Handle<Pending>> {
    Some(world.pending.push(Pending { one, other, rest }))
}

fn unequal() -> Refusal {
    refusal(Value::atom(1))
}

#[waits]
fn equate<'w>(
    world: &'w World,
    acting: Acting,
    pending: Option<Handle<Pending>>,
) -> Result<(), Refusal> {
    let Some(at) = pending else { return Ok(()) };
    let Pending {
        one: a,
        other: b,
        rest,
    } = *world.pending.get(at);
    if a == b {
        return equate(world, acting, rest).await;
    }
    let (ta, tb) = (world.term(a), world.term(b));
    if let Some(Term::Wrap(x)) = ta {
        return equate(world, acting, pushed(world, *x, b, rest)).await;
    }
    if let Some(Term::Wrap(x)) = tb {
        return equate(world, acting, pushed(world, *x, a, rest)).await;
    }
    let selected = match (ta, tb) {
        (Some(Term::Select(y)), _) => Some((*y, b)),
        (_, Some(Term::Select(y))) => Some((*y, a)),
        _ => None,
    };
    if let Some((y, o)) = selected {
        let hole = y.as_hole(world).expect("`sel` of a hole");
        let read: Value = head(hole).await;
        let chosen = world.value(Term::Select(read));
        return equate(world, acting, pushed(world, chosen, o, rest)).await;
    }
    if let (Some(m), Some(n)) = (a.number(world), b.number(world)) {
        return if m == n {
            equate(world, acting, rest).await
        } else {
            Err(unequal())
        };
    }
    if let Some(hole) = a.as_hole(world) {
        tell(acting, hole, b).await;
        return equate(world, acting, rest).await;
    }
    if let Some(hole) = b.as_hole(world) {
        tell(acting, hole, a).await;
        return equate(world, acting, rest).await;
    }
    match (ta, tb) {
        (Some(Term::Through(xs)), Some(Term::Through(ys))) if xs.len() == ys.len() => {
            let opened = Opened(world.openings.intern(Opening::Made {
                code: 900,
                arguments: world.arguments(vec![a, b]),
            }));
            let made = hole(acting, opened).await;
            let through = world.value(Term::Hole(made));
            let mut more = rest;
            for x in xs.iter().chain(ys.iter()).rev() {
                more = pushed(world, *x, through, more);
            }
            equate(world, acting, more).await
        }
        (Some(Term::Node(h, xs)), Some(Term::Node(k, ys)))
            if head_key(*h) == head_key(*k) && xs.len() == ys.len() =>
        {
            let mut more = rest;
            for (x, y) in xs.iter().zip(ys.iter()).rev() {
                more = pushed(world, *x, *y, more);
            }
            equate(world, acting, more).await
        }
        (Some(Term::Checked(_)), Some(Term::Checked(_))) => {
            checked(71, world.arguments(Vec::new())).await;
            equate(world, acting, rest).await
        }
        (Some(Term::Whole(_, h)), Some(Term::Whole(..))) => {
            let _: Value = head(h.as_hole(world).expect("`whole` of a hole")).await;
            equate(world, acting, rest).await
        }
        (Some(Term::Settled(h)), Some(Term::Settled(_))) => {
            let _: Value = settled(acting, h.as_hole(world).expect("`settled` of a hole")).await;
            equate(world, acting, rest).await
        }
        (Some(Term::Rounding(n)), Some(Term::Rounding(_))) => {
            let code = if *n < 10 { 40 } else { 41 };
            match ask(Asked {
                code,
                arguments: world.arguments(Vec::new()),
            })
            .await
            {
                Ok(v) if v == Value::atom(1) => equate(world, acting, rest).await,
                _ => Err(unequal()),
            }
        }
        (Some(Term::Asking(n)), Some(Term::Asking(m))) => {
            let _ = asked(world, 72, world.arguments(Vec::new())).await;
            tells::<Once>()
                .tell(Tried(0), Once(5), Single(Value::atom(3)))
                .await;
            post(Posted {
                code: 60,
                arguments: world.arguments(Vec::new()),
            })
            .await;
            if (*n + *m) % 2 == 0 {
                equate(world, acting, rest).await
            } else {
                Err(unequal())
            }
        }
        (Some(Term::Loop(_)), Some(Term::Node(24, ys))) if ys.len() == 1 => {
            equate(world, acting, pushed(world, a, ys[0], rest)).await
        }
        (Some(Term::Node(24, xs)), Some(Term::Loop(_))) if xs.len() == 1 => {
            equate(world, acting, pushed(world, b, xs[0], rest)).await
        }
        _ => Err(unequal()),
    }
}

// ------------------------------------------------------------ the runs

/// Asks the question of `code` over `arguments`: a block's own where
/// it is 10, 11 or 12 over none, as the search poses it.
#[waits]
fn asked<'w>(world: &'w World, code: u32, arguments: Arguments) -> Result<Value, Refusal> {
    if (10..13).contains(&code) && world.arguments.get(arguments).is_empty() {
        let block = code - 10;
        return if world.tries[block as usize] {
            ask(Tried(block)).await
        } else {
            ask(Block(block)).await
        };
    }
    if (70..80).contains(&code) {
        return ask(Counted { code, arguments })
            .await
            .map(|Number(n)| Value::atom(n));
    }
    ask(Asked { code, arguments }).await
}

/// A check of the code over the arguments (`holes.ml`, `check`): an
/// action posted, of its kind, or a question required to answer 0.
#[waits]
fn checked(code: u32, arguments: Arguments) {
    if (70..80).contains(&code) {
        return require(Counted { code, arguments }, Number(0)).await;
    }
    if !is_action(code) {
        return require(Asked { code, arguments }, Value::atom(0)).await;
    }
    match code {
        60..=69 => post(Posted { code, arguments }).await,
        52 | 53 => post(Held { code, arguments }).await,
        58 | 59 => post(Later { code, arguments }).await,
        _ => post(Chosen { code, arguments }).await,
    }
}

/// Fact `f`, of block `f / 10`, told `value`.
#[waits]
fn fact_told(fact: u32, value: Value) {
    let block = Tried(fact / 10);
    match fact % 10 {
        0..=4 => {
            tells::<Rising>()
                .tell(block, Rising(fact), Level(value))
                .await
        }
        5..=7 => tells::<Once>().tell(block, Once(fact), Single(value)).await,
        _ => {
            tells::<Gathered>()
                .tell(block, Gathered(fact), Most(value))
                .await
        }
    }
}

/// Goes on once fact `f` holds at least `value`.
#[waits]
fn fact_at_least(fact: u32, value: Value) {
    let block = Tried(fact / 10);
    match fact % 10 {
        0..=4 => at_least(owned(block, Rising(fact)), Level(value)).await,
        5..=7 => at_least(owned(block, Once(fact)), Single(value)).await,
        _ => at_least(owned(block, Gathered(fact)), Most(value)).await,
    }
}

/// Fact `f`'s value: final where it is read as told, whole where it is
/// read whole.
#[waits]
fn fact_read(acting: Acting, fact: u32) -> Value {
    let block = Tried(fact / 10);
    match fact % 10 {
        0..=4 => final_value(owned(block, Rising(fact))).await.0,
        5..=7 => final_value(owned(block, Once(fact))).await.0,
        _ => whole_value(acting, owned(block, Gathered(fact))).await.0,
    }
}

/// A run of a rule: each form a verb (`holes.ml`, `run`), the names
/// `names` bound.
#[waits]
fn interpret<'w>(
    world: &'w World,
    acting: Acting,
    run: &'w Run,
    names: Names,
) -> Result<Value, Refusal> {
    let value = |c| world.value_of(names, c);
    match run {
        Run::Answer(v) => Ok(value(v)),
        Run::Refuse(v) => Err(refusal(value(v))),
        Run::TakenBack => panic!("a rule cannot give the engine's refusal: the program is not run"),
        Run::Give(name) => match world.lookup(names, name) {
            Bound::Result(result) => result,
            other => panic!("a result where {other:?} is"),
        },
        Run::Tell {
            hole: x,
            value: v,
            then,
        } => {
            tell(acting, world.hole_of(names, x), value(v)).await;
            interpret(world, acting, then, names).await
        }
        Run::Head {
            hole: x,
            head: h,
            then,
        } => {
            let read: Value = head(world.hole_of(names, x)).await;
            let named = world.bind(names, h, Bound::Value(read.head_value(world)));
            interpret(world, acting, then, named).await
        }
        Run::Parts {
            hole: x,
            parts,
            then,
        } => {
            let read: Value = head(world.hole_of(names, x)).await;
            let list = Bound::List(read.parts(world).into_iter().map(Bound::Value).collect());
            interpret(world, acting, then, world.bind(names, parts, list)).await
        }
        Run::Settled {
            hole: x,
            value: v,
            found,
            open,
        } => {
            let hole = world.hole_of(names, x);
            match known_by(
                acting,
                world.reads_by(names),
                settled::<Value>(acting, hole),
            )
            .await
            {
                Some(read) => {
                    interpret(
                        world,
                        acting,
                        found,
                        world.bind(names, v, Bound::Value(read)),
                    )
                    .await
                }
                None => interpret(world, acting, open, names).await,
            }
        }
        Run::KnownBy {
            code,
            body,
            value: v,
            found,
            open,
        } => match known_by(
            acting,
            frame_stage(*code),
            interpret(world, acting, body, names),
        )
        .await
        {
            Some(Ok(read)) => {
                interpret(
                    world,
                    acting,
                    found,
                    world.bind(names, v, Bound::Value(read)),
                )
                .await
            }
            Some(Err(refused)) => Err(refused),
            None => interpret(world, acting, open, names).await,
        },
        Run::Hole {
            code,
            arguments,
            hole: x,
            then,
        } => {
            let opened = Opened(world.openings.intern(Opening::Made {
                code: *code,
                arguments: world.arguments(world.values_of(names, arguments)),
            }));
            let made = hole(acting, opened).await;
            let named = world.bind(names, x, Bound::Value(world.value(Term::Hole(made))));
            interpret(world, acting, then, named).await
        }
        Run::Holes {
            site,
            arguments,
            holes,
            then,
        } => {
            let arguments = world.values_of(names, arguments);
            made_holes(
                world,
                acting,
                *site,
                world.arguments(arguments),
                holes,
                0,
                then,
                names,
            )
            .await
        }
        Run::Check {
            codes,
            arguments,
            then,
        } => {
            let arguments = world.arguments(world.values_of(names, arguments));
            for at in 0..codes.len() {
                checked(codes[at], arguments).await;
            }
            interpret(world, acting, then, names).await
        }
        Run::MakeDecided {
            arguments,
            decided,
            then,
        } => {
            let by = DecidedBy(world.arguments(world.values_of(names, arguments)));
            let made = hole(acting, by).await;
            interpret(
                world,
                acting,
                then,
                world.bind(names, decided, Bound::Decided(made)),
            )
            .await
        }
        Run::Decide {
            decided,
            value: v,
            then,
        } => {
            decide(acting, world.decided_of(names, decided), value(v)).await;
            interpret(world, acting, then, names).await
        }
        Run::Bound {
            decided,
            value: v,
            then,
        } => {
            let read: Value = bound(world.decided_of(names, decided)).await;
            interpret(
                world,
                acting,
                then,
                world.bind(names, v, Bound::Value(read)),
            )
            .await
        }
        Run::AsDecided {
            value: v,
            decided,
            yes,
            no,
        } => match value(v).as_hole(world).and_then(Hole::decided) {
            Some(hole) => {
                interpret(
                    world,
                    acting,
                    yes,
                    world.bind(names, decided, Bound::Decided(hole)),
                )
                .await
            }
            None => interpret(world, acting, no, names).await,
        },
        Run::Attempt {
            body,
            answer,
            kept,
            refusal: refused,
            failed,
        } => match attempt(acting, interpret(world, acting, body, names)).await {
            Ok(v) => {
                interpret(
                    world,
                    acting,
                    kept,
                    world.bind(names, answer, Bound::Value(v)),
                )
                .await
            }
            Err(why) => {
                let data = why.data::<Value>().unwrap_or(Value::atom(0));
                interpret(
                    world,
                    acting,
                    failed,
                    world.bind(names, refused, Bound::Value(data)),
                )
                .await
            }
        },
        Run::Try(body) => attempt(acting, interpret(world, acting, body, names)).await,
        Run::Asks {
            question,
            arguments,
            answer,
            then,
        } => {
            match asked(
                world,
                *question,
                world.arguments(world.values_of(names, arguments)),
            )
            .await
            {
                Ok(v) => {
                    interpret(
                        world,
                        acting,
                        then,
                        world.bind(names, answer, Bound::Value(v)),
                    )
                    .await
                }
                Err(Refusal::Data(_)) => Err(refusal(Value::atom(0))),
                Err(taken) => Err(taken),
            }
        }
        Run::Ruled {
            question,
            arguments,
            answer,
            answered,
            result,
            other,
        } => {
            match asked(
                world,
                *question,
                world.arguments(world.values_of(names, arguments)),
            )
            .await
            {
                Ok(v) => {
                    interpret(
                        world,
                        acting,
                        answered,
                        world.bind(names, answer, Bound::Value(v)),
                    )
                    .await
                }
                Err(why) => {
                    interpret(
                        world,
                        acting,
                        other,
                        world.bind(names, result, Bound::Result(Err(why))),
                    )
                    .await
                }
            }
        }
        Run::TellFact {
            fact,
            value: v,
            then,
        } => {
            fact_told(*fact, value(v)).await;
            interpret(world, acting, then, names).await
        }
        Run::AtLeast {
            fact,
            value: v,
            then,
        } => {
            fact_at_least(*fact, value(v)).await;
            interpret(world, acting, then, names).await
        }
        Run::FinalValue {
            fact,
            value: v,
            then,
        }
        | Run::WholeValue {
            fact,
            value: v,
            then,
        } => {
            let read = fact_read(acting, *fact).await;
            interpret(
                world,
                acting,
                then,
                world.bind(names, v, Bound::Value(read)),
            )
            .await
        }
        Run::If { condition, yes, no } => {
            let next = if world.holds(names, condition) {
                yes
            } else {
                no
            };
            interpret(world, acting, next, names).await
        }
        Run::Let {
            pattern,
            value: v,
            then,
        } => {
            let bound = world.compute(names, v);
            interpret(world, acting, then, world.bind(names, pattern, bound)).await
        }
        Run::Case {
            value: v,
            head: h,
            parts,
            yes,
            no,
        } => match world.term(value(v)) {
            Some(Term::Node(head, own)) => {
                let named = world.bind(names, h, Bound::Value(Value::atom(*head)));
                let list = Bound::List(own.iter().copied().map(Bound::Value).collect());
                interpret(world, acting, yes, world.bind(named, parts, list)).await
            }
            _ => interpret(world, acting, no, names).await,
        },
    }
}

/// The holes `holes[at..]`, the `i`-th described by `site` over the
/// arguments and `i`, then `then`.
#[waits]
#[expect(
    clippy::too_many_arguments,
    reason = "a run's frame: what it reads, by name"
)]
fn made_holes<'w>(
    world: &'w World,
    acting: Acting,
    site: u32,
    arguments: Arguments,
    holes: &'w [Pattern],
    at: usize,
    then: &'w Run,
    names: Names,
) -> Result<Value, Refusal> {
    if at == holes.len() {
        return interpret(world, acting, then, names).await;
    }
    let opened = {
        let mut described = world.arguments.get(arguments).to_vec();
        described.push(Value::atom(at as u32));
        Opened(world.openings.intern(Opening::Made {
            code: site,
            arguments: world.arguments(described),
        }))
    };
    let made = hole(acting, opened).await;
    let named = world.bind(
        names,
        &holes[at],
        Bound::Value(world.value(Term::Hole(made))),
    );
    made_holes(world, acting, site, arguments, holes, at + 1, then, named).await
}

/// The rule of `code` on `arguments`; the refusal 77 where the program
/// gives none.
#[waits]
fn rule<'w>(
    world: &'w World,
    acting: Acting,
    code: u32,
    arguments: Arguments,
) -> Result<Value, Refusal> {
    let Some(rule) = world.rule(code) else {
        return Err(refusal(Value::atom(77)));
    };
    let list = Bound::List(
        world
            .arguments
            .get(arguments)
            .iter()
            .copied()
            .map(Bound::Value)
            .collect(),
    );
    let stage = Bound::Until(rule_stage(code, arguments));
    let names = world.bind(None, &Pattern::Name(STAGE_NAME.into()), stage);
    let names = world.bind(names, &rule.arguments, list);
    interpret(world, acting, &rule.run, names).await
}

/// The rule of a question of codes 70 to 79: its answer, an atom, as a
/// number.
#[waits]
fn counted<'w>(world: &'w World, code: u32, arguments: Arguments) -> Result<Number, Refusal> {
    let answer = rule(world, Acting::raw(), code, arguments).await?;
    Ok(Number(
        answer
            .atom_number()
            .expect("a question of codes 70 to 79 answers an atom"),
    ))
}

/// An action's or a choice's rule: its answer is no record.
#[waits]
fn performed<'w>(
    world: &'w World,
    acting: Acting,
    code: u32,
    arguments: Arguments,
) -> Result<(), Refusal> {
    rule(world, acting, code, arguments).await.map(|_| ())
}

/// The body of block `b`'s try: what its rule's `(try …)` runs.
#[waits]
fn tried<'w>(world: &'w World, acting: Acting, block: u32) -> Result<Value, Refusal> {
    let rule = world.rule(10 + block).expect("a block tried has a rule");
    let Run::Try(body) = &rule.run else {
        unreachable!("a block tried opens its try first")
    };
    interpret(world, acting, body, None).await
}

/// The language of the reference, over a program's world.
pub type Listing<'w> = impl Rules<'w, World>;

#[define_opaque(Listing)]
pub fn listing<'w>() -> Listing<'w> {
    NothingIn::<World>::new()
        .answer(|question: Asked, world: &'w World| {
            rule(world, Acting::raw(), question.code, question.arguments)
        })
        .answer(|question: Counted, world: &'w World| {
            counted(world, question.code, question.arguments)
        })
        .answer(|Block(block): Block, world: &'w World| {
            rule(
                world,
                Acting::raw(),
                10 + block,
                world.arguments(Vec::new()),
            )
        })
        .block(|Tried(block): Tried, acting: Acting, world: &'w World| tried(world, acting, block))
        .perform(|action: Posted, acting: Acting, world: &'w World| {
            performed(world, acting, action.code, action.arguments)
        })
        .choose(|choice: Chosen, acting: Acting, world: &'w World| {
            performed(world, acting, choice.code, choice.arguments)
        })
        .choose(|choice: Held, acting: Acting, world: &'w World| {
            performed(world, acting, choice.code, choice.arguments)
        })
        .choose(|choice: Later, acting: Acting, world: &'w World| {
            performed(world, acting, choice.code, choice.arguments)
        })
        .fact::<Rising>()
        .fact::<Once>()
        .whole_fact::<Gathered>()
        .fallback::<StageOne>()
        .fallback::<StageThree>()
        .fallback::<StageFive>()
        .description::<DecidedBy>()
        .equation(equation)
}

/// The blocks a program runs, each as the question it is asked as.
pub fn blocks(world: &World) -> Vec<luminus_rules::Posed> {
    (0..world.program.blocks())
        .map(|block| {
            if world.tries[block as usize] {
                luminus_rules::posed(Tried(block))
            } else {
                luminus_rules::posed(Block(block))
            }
        })
        .collect()
}

/// Whether the program can be written in Rust: a rule cannot give the
/// engine's refusal itself, which `Engine.v`'s programs can.
pub fn writable(program: &Program) -> Result<(), &'static str> {
    fn gives_taken_back(run: &Run) -> bool {
        match run {
            Run::TakenBack => true,
            Run::Answer(_) | Run::Refuse(_) | Run::Give(_) => false,
            Run::Tell { then, .. }
            | Run::Head { then, .. }
            | Run::Parts { then, .. }
            | Run::Hole { then, .. }
            | Run::Holes { then, .. }
            | Run::Check { then, .. }
            | Run::MakeDecided { then, .. }
            | Run::Decide { then, .. }
            | Run::Bound { then, .. }
            | Run::Asks { then, .. }
            | Run::TellFact { then, .. }
            | Run::AtLeast { then, .. }
            | Run::FinalValue { then, .. }
            | Run::WholeValue { then, .. }
            | Run::Let { then, .. } => gives_taken_back(then),
            Run::Try(body) => gives_taken_back(body),
            Run::Settled {
                found: a, open: b, ..
            }
            | Run::AsDecided { yes: a, no: b, .. }
            | Run::If { yes: a, no: b, .. }
            | Run::Case { yes: a, no: b, .. }
            | Run::Ruled {
                answered: a,
                other: b,
                ..
            } => gives_taken_back(a) || gives_taken_back(b),
            Run::Attempt {
                body, kept, failed, ..
            }
            | Run::KnownBy {
                body,
                found: kept,
                open: failed,
                ..
            } => gives_taken_back(body) || gives_taken_back(kept) || gives_taken_back(failed),
        }
    }
    if program.rules.iter().any(|rule| gives_taken_back(&rule.run)) {
        return Err("a rule gives the engine's refusal itself, which only the engine makes");
    }
    Ok(())
}

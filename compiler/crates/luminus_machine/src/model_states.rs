//! The store against the model's states (`tests/reference/store.cases`,
//! written by `scratchpad/proof/search/checks_store.ml`): each state the
//! search reaches, built by the store from the same equations, reads the
//! same classes, canonical members, heads and settled values in every
//! view; and each tell, decision, read of a head and fact told that a task
//! of the state could take leaves every layer and the equations posted as
//! the model's does.
//!
//! The language is the reference's (`holes.ml`, "the language"): values
//! are terms, ordered by their text.

#[path = "../tests/reference/read.rs"]
#[expect(dead_code, reason = "the store reads the values and holes alone")]
mod read;

use std::cell::RefCell;
use std::cmp::Ordering;
use std::path::Path;

use luminus_structures::{Map, Set};

use crate::explanation::Sources;
use crate::language::{Language, Shape};
use crate::store::{Decision, Equality, Facts, GroupIndex, Kind, Store, Work};
use crate::tell::Teller;
use read::{Expression, HoleName, Term};

// ------------------------------------------------------------ the language

/// The reference's language, its values and holes interned.
#[derive(Default)]
struct Terms {
    terms: RefCell<Vec<(Term, String)>>,
    numbers: RefCell<Map<Term, u32>>,
    holes: RefCell<Vec<HoleName>>,
    hole_numbers: RefCell<Map<HoleName, u32>>,
}

/// A piece of a text left to write.
enum Piece<'t> {
    Term(&'t Term),
    Hole(&'t HoleName),
    Text(String),
}

/// `open`, each part after a space, and the closing parenthesis, left to
/// write on `todo`.
fn listed<'t>(todo: &mut Vec<Piece<'t>>, open: String, parts: &'t [Term]) {
    todo.push(Piece::Text(")".to_owned()));
    for part in parts.iter().rev() {
        todo.push(Piece::Term(part));
        todo.push(Piece::Text(" ".to_owned()));
    }
    todo.push(Piece::Text(open));
}

/// A term's text, as `holes.ml`'s `content` writes it, a hole as its
/// `hole_text`: the order by structure compares it. A loop over a stack
/// of what is left to write.
fn content(term: &Term) -> String {
    let mut text = String::new();
    let mut todo = vec![Piece::Term(term)];
    while let Some(piece) = todo.pop() {
        match piece {
            Piece::Text(written) => text.push_str(&written),
            Piece::Hole(HoleName::Described {
                block,
                decided,
                code,
                arguments,
            }) => {
                todo.push(Piece::Text("]".to_owned()));
                for argument in arguments.iter().rev() {
                    todo.push(Piece::Term(argument));
                    todo.push(Piece::Text(" ".to_owned()));
                }
                todo.push(Piece::Text(format!(
                    "{block}{}[{code}",
                    if *decided { "!" } else { "" }
                )));
            }
            Piece::Hole(HoleName::Part { whole, head, index }) => {
                todo.push(Piece::Text(format!(".{head}.{index})")));
                todo.push(Piece::Hole(whole));
                todo.push(Piece::Text("(".to_owned()));
            }
            Piece::Term(term) => match term {
                Term::Atom(n) => text.push_str(&n.to_string()),
                Term::Node(head, parts) => listed(&mut todo, format!("({head}"), parts),
                Term::Hole(hole) => {
                    todo.push(Piece::Hole(hole));
                    todo.push(Piece::Text("?".to_owned()));
                }
                Term::Next(x) => listed(&mut todo, "(next".to_owned(), std::slice::from_ref(x)),
                Term::Through(parts) => listed(&mut todo, "(thr".to_owned(), parts),
                Term::Loop(k) => text.push_str(&format!("(loop {k})")),
                Term::Checked(k) => text.push_str(&format!("(checked {k})")),
                Term::Asking(k) => text.push_str(&format!("(asking {k})")),
                Term::Whole(k, h) => {
                    listed(&mut todo, format!("(whole {k}"), std::slice::from_ref(h))
                }
                Term::Settled(h) => {
                    listed(&mut todo, "(settled".to_owned(), std::slice::from_ref(h))
                }
                Term::Rounding(k) => text.push_str(&format!("(rounding {k})")),
                Term::Select(y) => listed(&mut todo, "(sel".to_owned(), std::slice::from_ref(y)),
                Term::Wrap(x) => listed(&mut todo, "(wrap".to_owned(), std::slice::from_ref(x)),
            },
        }
    }
    text
}

impl Terms {
    fn value(&self, term: &Term) -> u32 {
        if let Some(number) = self.numbers.borrow().get(term) {
            return *number;
        }
        let mut terms = self.terms.borrow_mut();
        let number = u32::try_from(terms.len()).expect("few terms");
        terms.push((term.clone(), content(term)));
        self.numbers.borrow_mut().insert(term.clone(), number);
        number
    }

    fn term(&self, value: u32) -> Term {
        self.terms.borrow()[value as usize].0.clone()
    }

    fn hole(&self, name: &HoleName) -> u32 {
        if let Some(number) = self.hole_numbers.borrow().get(name) {
            return *number;
        }
        let mut holes = self.holes.borrow_mut();
        let number = u32::try_from(holes.len()).expect("few holes");
        holes.push(name.clone());
        self.hole_numbers.borrow_mut().insert(name.clone(), number);
        number
    }

    fn hole_name(&self, hole: u32) -> HoleName {
        self.holes.borrow()[hole as usize].clone()
    }

    fn text(&self, value: u32) -> String {
        self.terms.borrow()[value as usize].1.clone()
    }
}

impl Language for Terms {
    type Value = u32;
    type Head = u32;
    type Hole = u32;
    type Fact = u32;

    fn shape(&self, value: u32, parts: &mut Vec<u32>) -> Shape<u32, u32> {
        match self.term(value) {
            Term::Atom(n) => Shape::Head(n),
            Term::Node(head, terms) => {
                parts.extend(terms.iter().map(|t| self.value(t)));
                Shape::Head(head)
            }
            Term::Hole(name) => Shape::Hole(self.hole(&name)),
            Term::Select(_) => Shape::Waits,
            _ => Shape::Other,
        }
    }

    fn hole_value(&self, hole: u32) -> u32 {
        self.value(&Term::Hole(self.hole_name(hole)))
    }

    fn head_key(&self, head: u32) -> u32 {
        if head >= 1000 { head - head % 10 } else { head }
    }

    fn own_head(&self, _: u32, key: u32) -> u32 {
        self.head_key(key)
    }

    fn with_parts(&self, head: u32, parts: &[u32]) -> u32 {
        if parts.is_empty() {
            self.value(&Term::Atom(head))
        } else {
            self.value(&Term::Node(
                head,
                parts.iter().map(|p| self.term(*p)).collect(),
            ))
        }
    }

    /// One more than the deepest part of a head over parts, else 0: the
    /// most heads over parts on a way down, a loop over a stack.
    fn depth(&self, value: u32) -> u32 {
        let term = self.term(value);
        let mut deepest = 0;
        let mut todo = vec![(&term, 1)];
        while let Some((at, level)) = todo.pop() {
            if let Term::Node(_, parts) = at {
                deepest = deepest.max(level);
                todo.extend(parts.iter().map(|part| (part, level + 1)));
            }
        }
        deepest
    }

    fn compare_values(&self, one: u32, other: u32) -> Ordering {
        let terms = self.terms.borrow();
        terms[one as usize].1.cmp(&terms[other as usize].1)
    }

    fn compare_heads(&self, one: u32, other: u32) -> Ordering {
        one.cmp(&other)
    }

    fn decides(&self, hole: u32) -> bool {
        matches!(
            self.hole_name(hole),
            HoleName::Described { decided: true, .. }
        )
    }

    fn opened(&self, hole: u32) -> bool {
        matches!(
            self.hole_name(hole),
            HoleName::Described { decided: false, .. }
        )
    }

    /// `holes.ml`'s `fact_join`: by the fact's last digit, 0 to 4 rise over
    /// the atoms 0 to 9 by the greatest, 5 to 7 are told once, 8 and 9 are
    /// joined by the greatest.
    fn fact_join(&self, fact: u32, one: u32, other: u32) -> Option<u32> {
        let atom = |value: u32| match self.term(value) {
            Term::Atom(n) => Some(n),
            _ => None,
        };
        let (a, b) = (atom(one), atom(other));
        let greatest = || if a >= b { one } else { other };
        match fact % 10 {
            8 | 9 => Some(greatest()),
            0..5 if a.is_some_and(|n| n <= 9) && b.is_some_and(|n| n <= 9) => Some(greatest()),
            _ => (one == other).then_some(one),
        }
    }
}

// ------------------------------------------------------------ the cases

type Gid = Vec<u32>;

/// A group as the model's state holds it.
#[derive(Clone, PartialEq, Debug)]
struct Written {
    gid: Gid,
    up: Gid,
    kind: String,
    failed: bool,
    equations: Vec<(u32, u32, bool)>,
    equated: Vec<(u32, u32)>,
    made: Vec<u32>,
    kept: Vec<u32>,
    facts: Vec<(u32, u32)>,
}

fn gid(e: &Expression) -> Gid {
    e.list()
        .expect("a name")
        .iter()
        .map(|n| n.number().expect("a number"))
        .collect()
}

fn items<'e>(e: &'e Expression, tag: &str) -> &'e [Expression] {
    let (found, rest) = e.tagged().expect("a list");
    assert_eq!(found, tag);
    rest
}

impl Terms {
    fn read_value(&self, e: &Expression) -> u32 {
        self.value(&Term::read(e).expect("a value"))
    }

    fn read_hole(&self, e: &Expression) -> u32 {
        self.hole(&HoleName::read(e).expect("a hole"))
    }

    fn read_option<T>(&self, e: &Expression, read: impl Fn(&Expression) -> T) -> Option<T> {
        match e {
            Expression::Word(word) if word == "none" => None,
            _ => Some(read(e)),
        }
    }

    fn read_group(&self, e: &Expression) -> Written {
        let rest = items(e, "group");
        let pairs = |e: &Expression, tag: &str| -> Vec<(u32, u32)> {
            items(e, tag)
                .iter()
                .map(|p| {
                    let p = p.list().expect("a pair");
                    (self.read_value(&p[0]), self.read_value(&p[1]))
                })
                .collect()
        };
        Written {
            gid: gid(&rest[0]),
            up: gid(&rest[1]),
            kind: rest[2].word().expect("a kind").to_owned(),
            failed: rest[3].word().expect("a flag") == "true",
            equations: items(&rest[4], "equations")
                .iter()
                .map(|q| {
                    let q = q.list().expect("an equation");
                    (
                        self.read_value(&q[0]),
                        self.read_value(&q[1]),
                        q[2].word().expect("a flag") == "true",
                    )
                })
                .collect(),
            equated: pairs(&rest[5], "equated"),
            made: items(&rest[6], "made")
                .iter()
                .map(|h| self.read_hole(h))
                .collect(),
            kept: items(&rest[7], "kept")
                .iter()
                .map(|h| self.read_hole(h))
                .collect(),
            facts: items(&rest[8], "facts")
                .iter()
                .map(|p| {
                    let p = p.list().expect("a fact");
                    (p[0].number().expect("a fact"), self.read_value(&p[1]))
                })
                .collect(),
        }
    }
}

/// A state's stores, one for each block, with where each group is.
struct Built {
    stores: Map<Gid, Store<Terms>>,
    at: Map<Gid, (Gid, GroupIndex)>,
    root: Facts<Terms>,
}

impl Built {
    fn store(&self, g: &Gid) -> (&Store<Terms>, GroupIndex) {
        let (block, index) = &self.at[g];
        (&self.stores[block], *index)
    }
}

fn kind_of(written: &str) -> Kind {
    match written {
        "block" => Kind::Block,
        "try" => Kind::Try,
        "frame" => Kind::Frame,
        "trial" => Kind::Trial,
        "round" => Kind::Round,
        other => panic!("a group of kind {other}"),
    }
}

/// The stores of a state's groups, the outer first; each group's
/// equations assumed from the outside in or from the inside out.
fn build(terms: &Terms, groups: &[Written], inside_out: bool) -> Built {
    let mut built = Built {
        stores: Map::new(),
        at: Map::new(),
        root: Map::new(),
    };
    for g in groups {
        if g.gid.is_empty() {
            assert!(g.equations.is_empty(), "Root holds no equation");
            for (fact, value) in &g.facts {
                built.root.insert(*fact, *value);
            }
            continue;
        }
        if g.up.is_empty() {
            assert_eq!(g.kind, "block");
            built.stores.insert(g.gid.clone(), Store::new(false));
            let block = built.stores[&g.gid].block();
            built.at.insert(g.gid.clone(), (g.gid.clone(), block));
        } else {
            let (block, up) = built.at[&g.up].clone();
            let index = built
                .stores
                .get_mut(&block)
                .expect("a store")
                .open(up, kind_of(&g.kind));
            built.at.insert(g.gid.clone(), (block, index));
        }
    }
    let order: Vec<&Written> = if inside_out {
        groups.iter().rev().collect()
    } else {
        groups.iter().collect()
    };
    for g in order.iter().filter(|g| !g.gid.is_empty()) {
        let (block, index) = built.at[&g.gid].clone();
        let store = built.stores.get_mut(&block).expect("a store");
        for (one, other, by_rule) in &g.equations {
            store.assume(
                terms,
                index,
                Equality {
                    one: *one,
                    other: *other,
                    by_rule: *by_rule,
                    because: Sources::NONE,
                },
            );
        }
        for pair in &g.equated {
            store.layer_mut(index).equated.insert(*pair);
        }
        for hole in &g.made {
            store.made_in(terms, index, *hole);
        }
        for hole in &g.kept {
            store.layer_mut(index).kept_makers.insert(*hole);
        }
        for (fact, value) in &g.facts {
            store.hold_fact(index, *fact, *value);
        }
        store.group_mut(index).failed = g.failed;
    }
    for store in built.stores.values_mut() {
        store.work = Work::default();
        store.well_formed().expect("a store built from a state");
    }
    built
}

/// What a view reads, against the model's `(view ...)`.
fn check_view(terms: &Terms, built: &Built, e: &Expression, differences: &mut Vec<String>) {
    let rest = items(e, "view");
    let g = gid(&rest[0]);
    let (store, index) = built.store(&g);
    let mut roots = Set::new();
    for item in &rest[1..] {
        let (tag, parts) = item.tagged().expect("a part of a view");
        match tag {
            "class" => {
                let members: Vec<u32> = parts[0]
                    .list()
                    .expect("members")
                    .iter()
                    .map(|m| terms.read_value(m))
                    .collect();
                let canonical = terms.read_option(&parts[1], |c| terms.read_value(c));
                let root = store.class_root(index, members[0]);
                if !roots.insert(root) {
                    differences.push(format!(
                        "{g:?}: the class of {} is another's",
                        terms.text(members[0])
                    ));
                }
                for m in &members {
                    if store.class_root(index, *m) != root {
                        differences.push(format!(
                            "{g:?}: {} and {} apart",
                            terms.text(members[0]),
                            terms.text(*m)
                        ));
                    }
                }
                let found = store.summary(terms, index, members[0]).canonical();
                if found != canonical {
                    differences.push(format!(
                        "{g:?}: the canonical member of {}: {:?} where the model has {:?}",
                        terms.text(members[0]),
                        found.map(|v| terms.text(v)),
                        canonical.map(|v| terms.text(v))
                    ));
                }
            }
            "hole" => {
                let hole = terms.read_hole(&parts[0]);
                let settled = terms.read_option(&parts[1], |v| terms.read_value(v));
                let head = terms.read_option(&parts[2], |h| {
                    let h = h.list().expect("a head");
                    (
                        h[0].number().expect("a head"),
                        h[1].number().expect("a number"),
                    )
                });
                let found = store.settled_value(terms, index, hole);
                if found != settled {
                    differences.push(format!(
                        "{g:?}: {} settles at {:?} where the model has {:?}",
                        terms.text(terms.hole_value(hole)),
                        found.map(|v| terms.text(v)),
                        settled.map(|v| terms.text(v))
                    ));
                }
                let found = store.class_head(terms, index, hole);
                if found != head {
                    differences.push(format!(
                        "{g:?}: the head of {}: {found:?} where the model has {head:?}",
                        terms.text(terms.hole_value(hole))
                    ));
                }
            }
            other => panic!("a view's {other}"),
        }
    }
}

/// The classes of a list of equations, each sorted, and the decisions.
fn closure_of(
    terms: &Terms,
    equations: &[(u32, u32, bool)],
) -> (Vec<Vec<String>>, Vec<(String, String)>) {
    let mut class: Map<u32, usize> = Map::new();
    let mut classes: Vec<Vec<u32>> = Vec::new();
    for (one, other, _) in equations {
        let a = *class.entry(*one).or_insert_with(|| {
            classes.push(vec![*one]);
            classes.len() - 1
        });
        let b = *class.entry(*other).or_insert_with(|| {
            classes.push(vec![*other]);
            classes.len() - 1
        });
        if a != b {
            let moved = std::mem::take(&mut classes[b]);
            for m in &moved {
                class.insert(*m, a);
            }
            classes[a].extend(moved);
        }
    }
    let mut texts: Vec<Vec<String>> = classes
        .into_iter()
        .filter(|c| !c.is_empty())
        .map(|c| {
            let mut t: Vec<String> = c.iter().map(|v| terms.text(*v)).collect();
            t.sort();
            t
        })
        .collect();
    texts.sort();
    let mut decisions: Vec<(String, String)> = equations
        .iter()
        .filter(|e| e.2)
        .map(|(a, b, _)| {
            let (a, b) = (terms.text(*a), terms.text(*b));
            if a <= b { (a, b) } else { (b, a) }
        })
        .collect();
    decisions.sort();
    decisions.dedup();
    (texts, decisions)
}

/// A group of the store, written as the model writes it, its equations
/// by their closure.
fn layer_of(terms: &Terms, store: &Store<Terms>, index: GroupIndex) -> String {
    let layer = store.layer(index);
    let mut own: Map<u32, Vec<String>> = Map::new();
    for (value, root) in layer.own.members() {
        own.entry(root).or_default().push(terms.text(value));
    }
    let mut classes: Vec<Vec<String>> = own
        .into_values()
        .map(|mut c| {
            c.sort();
            c
        })
        .collect();
    classes.sort();
    let (_, decisions) = closure_of(
        terms,
        &layer
            .equations
            .iter()
            .map(|e| (e.one, e.other, e.by_rule))
            .collect::<Vec<_>>(),
    );
    let mut decided: Vec<String> = layer
        .decisions
        .iter()
        .map(|(hole, d)| match d {
            Decision::One(v) => {
                format!("{} {}", terms.text(terms.hole_value(*hole)), terms.text(*v))
            }
            Decision::Disagree => format!("{} two", terms.text(terms.hole_value(*hole))),
        })
        .collect();
    decided.sort();
    let mut equated: Vec<String> = layer
        .equated
        .iter()
        .map(|(a, b)| format!("{} {}", terms.text(*a), terms.text(*b)))
        .collect();
    equated.sort();
    let mut made: Vec<String> = layer
        .made
        .iter()
        .map(|h| terms.text(terms.hole_value(*h)))
        .collect();
    made.sort();
    let mut kept: Vec<String> = layer
        .kept_makers
        .iter()
        .map(|h| terms.text(terms.hole_value(*h)))
        .collect();
    kept.sort();
    let mut facts: Vec<String> = layer
        .facts
        .iter()
        .map(|(f, v)| format!("{f} {}", terms.text(*v)))
        .collect();
    facts.sort();
    format!(
        "failed {} classes {classes:?} decisions {decisions:?} decided {decided:?} equated {equated:?} made {made:?} kept {kept:?} facts {facts:?}",
        store.group(index).failed
    )
}

/// A group of the model's state, written as `layer_of` writes one.
fn written_layer(terms: &Terms, g: &Written) -> String {
    let (classes, decisions) = closure_of(terms, &g.equations);
    let mut decided: Map<u32, Decision<u32>> = Map::new();
    for (one, other, by_rule) in &g.equations {
        if *by_rule
            && let Some((hole, value)) = crate::store::decided_side(
                terms,
                Equality {
                    one: *one,
                    other: *other,
                    by_rule: true,
                    because: Sources::NONE,
                },
            )
        {
            let d = match decided.get(&hole) {
                Some(Decision::One(v)) if *v == value => Decision::One(value),
                Some(_) => Decision::Disagree,
                None => Decision::One(value),
            };
            decided.insert(hole, d);
        }
    }
    let mut decided: Vec<String> = decided
        .iter()
        .map(|(hole, d)| match d {
            Decision::One(v) => {
                format!("{} {}", terms.text(terms.hole_value(*hole)), terms.text(*v))
            }
            Decision::Disagree => format!("{} two", terms.text(terms.hole_value(*hole))),
        })
        .collect();
    decided.sort();
    let sorted = |mut v: Vec<String>| {
        v.sort();
        v.dedup();
        v
    };
    let equated = sorted(
        g.equated
            .iter()
            .map(|(a, b)| format!("{} {}", terms.text(*a), terms.text(*b)))
            .collect(),
    );
    let made = sorted(
        g.made
            .iter()
            .map(|h| terms.text(terms.hole_value(*h)))
            .collect(),
    );
    let kept = sorted(
        g.kept
            .iter()
            .map(|h| terms.text(terms.hole_value(*h)))
            .collect(),
    );
    let facts = sorted(
        g.facts
            .iter()
            .map(|(f, v)| format!("{f} {}", terms.text(*v)))
            .collect(),
    );
    format!(
        "failed {} classes {classes:?} decisions {decisions:?} decided {decided:?} equated {equated:?} made {made:?} kept {kept:?} facts {facts:?}",
        g.failed
    )
}

/// What the tells measured: their count and their work, summed.
#[derive(Default)]
struct Measured {
    tells: u64,
    work: Work,
}

/// A case of a state taken by the store, against what the model's state
/// came to.
fn check_case(
    terms: &Terms,
    groups: &[Written],
    built: &Built,
    case: &Expression,
    after: &Expression,
    measured: &mut Measured,
    differences: &mut Vec<String>,
) {
    let (tag, rest) = case.tagged().expect("a case");
    let g = gid(&rest[0]);
    let (block, index) = built.at[&g].clone();
    let mut store = built.stores[&block].clone();
    store.work = Work::default();
    let fits = match tag {
        "tell" => {
            let about = terms.read_option(&rest[3], |h| terms.read_hole(h));
            let told = terms.read_value(&rest[2]);
            let holes = crate::store::holes_in(terms, told).expect("a value measured");
            assert!(
                holes.iter().all(|h| store.made_around(index, *h)),
                "{case}: the model tells a hole made nowhere around"
            );
            store.tell(
                terms,
                index,
                Teller {
                    from: Sources::NONE,
                    about,
                },
                terms.read_value(&rest[1]),
                terms.read_value(&rest[2]),
            );
            measured.tells += 1;
            let w = store.work;
            measured.work.equates += w.equates;
            measured.work.finds += w.finds;
            measured.work.unions += w.unions;
            measured.work.meetings += w.meetings;
            measured.work.taken_apart += w.taken_apart;
            measured.work.equation_tasks += w.equation_tasks;
            assert_eq!(w.finds, 2 * w.equates, "a tell finds each side once");
            assert!(
                w.unions <= w.equates,
                "a tell unites once at most for each equation it meets"
            );
            true
        }
        "decide" => {
            let hole = terms.read_hole(&rest[1]);
            store.decide(
                terms,
                index,
                Teller::from(Sources::NONE),
                None,
                hole,
                terms.read_value(&rest[2]),
            );
            true
        }
        "head" => {
            let whole = HoleName::read(&rest[1]).expect("a hole");
            let head = rest[2].number().expect("a head");
            let n = rest[3].number().expect("a number");
            let parts: Vec<u32> = (0..n)
                .map(|i| {
                    terms.hole(&HoleName::Part {
                        whole: Box::new(whole.clone()),
                        head,
                        index: i,
                    })
                })
                .collect();
            store.read_head(
                terms,
                index,
                Sources::NONE,
                terms.hole(&whole),
                head,
                &parts,
            );
            true
        }
        "fact" => store.told_in(
            terms,
            &built.root,
            index,
            rest[1].number().expect("a fact"),
            terms.read_value(&rest[2]),
            Sources::NONE,
        ),
        "kept" => {
            let from = gid(&rest[1]);
            let (_, from_index) = built.at[&from].clone();
            store.keep_equation(
                terms,
                index,
                from_index,
                Equality {
                    one: terms.read_value(&rest[2]),
                    other: terms.read_value(&rest[3]),
                    by_rule: rest[4].word().expect("a flag") == "true",
                    because: Sources::NONE,
                },
            );
            true
        }
        other => panic!("a case {other}"),
    };
    if let Err(broken) = store.well_formed() {
        differences.push(format!("{case}: {broken}"));
    }
    let (after_tag, after_rest) = after.tagged().expect("an after");
    if after_tag == "refused" {
        if fits {
            differences.push(format!("{case}: the model's view refuses it"));
        }
        return;
    }
    if !fits {
        differences.push(format!("{case}: the store's view refuses it"));
        return;
    }
    if let [Expression::List(fault)] = after_rest
        && fault
            .first()
            .is_some_and(|w| matches!(w, Expression::Word(w) if w == "fault"))
    {
        differences.push(format!("{case}: the model faults"));
        return;
    }
    let mut expected: Map<Gid, Written> = groups
        .iter()
        .filter(|g| !g.gid.is_empty())
        .map(|g| (g.gid.clone(), g.clone()))
        .collect();
    let mut tasks_written = Vec::new();
    for item in after_rest {
        match item.tagged().expect("a part of an after").0 {
            "group" => {
                let g = terms.read_group(item);
                expected.insert(g.gid.clone(), g);
            }
            "tasks" => {
                for t in items(item, "tasks") {
                    let t = t.list().expect("a task");
                    let mut text = format!(
                        "{:?} {} {}",
                        gid(&t[0]),
                        terms.text(terms.read_value(&t[1])),
                        terms.text(terms.read_value(&t[2]))
                    );
                    if let Some(about) = terms.read_option(&t[3], |h| terms.read_hole(h)) {
                        text.push_str(&format!(" about {}", terms.text(terms.hole_value(about))));
                    }
                    tasks_written.push(text);
                }
            }
            other => panic!("an after's {other}"),
        }
    }
    for (g, written) in &expected {
        let (b, i) = &built.at[g];
        if *b != block {
            continue;
        }
        let found = layer_of(terms, &store, *i);
        let wanted = written_layer(terms, written);
        if found != wanted {
            differences.push(format!(
                "{case}: group {g:?}\n  store {found}\n  model {wanted}"
            ));
        }
    }
    let name_of: Map<GroupIndex, Gid> = built
        .at
        .iter()
        .filter(|(_, (b, _))| *b == block)
        .map(|(g, (_, i))| (*i, g.clone()))
        .collect();
    let mut tasks_found: Vec<String> = store
        .tasks
        .iter()
        .map(|t| {
            let mut text = format!(
                "{:?} {} {}",
                name_of[&t.group],
                terms.text(t.one),
                terms.text(t.other)
            );
            if let Some(about) = t.about {
                text.push_str(&format!(" about {}", terms.text(terms.hole_value(about))));
            }
            text
        })
        .collect();
    tasks_found.sort();
    tasks_written.sort();
    if tasks_found != tasks_written {
        differences.push(format!(
            "{case}: equations posted {tasks_found:?} where the model posts {tasks_written:?}"
        ));
    }
}

/// Every view of a block's store, each class by the text of its members,
/// over the values the written groups name.
/// A group's view: its classes and each value's canonical member.
type View = (Gid, Vec<Vec<String>>, Vec<Option<String>>);

fn views_of(terms: &Terms, built: &Built, block: &Gid, groups: &[Written]) -> Vec<View> {
    let store = &built.stores[block];
    let mut values: Vec<u32> = Vec::new();
    for g in groups {
        for (one, other, _) in &g.equations {
            values.extend([*one, *other]);
        }
    }
    values.sort_unstable();
    values.dedup();
    let mut views = Vec::new();
    for g in groups {
        let Some((b, index)) = built.at.get(&g.gid) else {
            continue;
        };
        if b != block {
            continue;
        }
        let mut classes: Map<u32, Vec<String>> = Map::new();
        for v in &values {
            classes
                .entry(store.class_root(*index, *v))
                .or_default()
                .push(terms.text(*v));
        }
        let canonical: Vec<Option<String>> = values
            .iter()
            .map(|v| {
                store
                    .summary(terms, *index, *v)
                    .canonical()
                    .map(|c| terms.text(c))
            })
            .collect();
        let mut classes: Vec<Vec<String>> = classes.into_values().collect();
        classes.sort();
        views.push((g.gid.clone(), classes, canonical));
    }
    views
}

/// The store moves and clears groups as a store built with them where
/// they are now: in each state, the innermost group that has a group
/// around its group around moved there, and the innermost group cleared.
fn check_moves(terms: &Terms, groups: &[Written], built: &Built, differences: &mut Vec<String>) {
    let Some(innermost) = groups
        .iter()
        .filter(|g| !g.gid.is_empty() && !g.up.is_empty())
        .max_by_key(|g| built.store(&g.gid).0.depth(built.store(&g.gid).1))
    else {
        return;
    };
    let block = built.at[&innermost.gid].0.clone();
    // cleared
    let gone: Vec<Gid> = {
        let (store, index) = built.store(&innermost.gid);
        let inside = store.subtree(index);
        built
            .at
            .iter()
            .filter(|(_, (b, i))| *b == block && inside.contains(i))
            .map(|(g, _)| g.clone())
            .collect()
    };
    let mut cleared = Built {
        stores: built.stores.clone(),
        at: built.at.clone(),
        root: built.root.clone(),
    };
    let index = cleared.at[&innermost.gid].1;
    cleared
        .stores
        .get_mut(&block)
        .expect("a store")
        .clear(index);
    if let Err(broken) = cleared.stores[&block].well_formed() {
        differences.push(format!("clearing {:?}: {broken}", innermost.gid));
    }
    for g in &gone {
        cleared.at.remove(g);
    }
    let left: Vec<Written> = groups
        .iter()
        .filter(|g| !gone.contains(&g.gid))
        .cloned()
        .collect();
    let fresh = build(terms, &left, false);
    if views_of(terms, &cleared, &block, &left) != views_of(terms, &fresh, &block, &left) {
        differences.push(format!("clearing {:?} leaves views apart", innermost.gid));
    }
    // moved
    let up = groups
        .iter()
        .find(|g| g.gid == innermost.up)
        .expect("the group around");
    if up.up.is_empty() {
        return;
    }
    let mut moved = Built {
        stores: built.stores.clone(),
        at: built.at.clone(),
        root: built.root.clone(),
    };
    let (index, to) = (moved.at[&innermost.gid].1, moved.at[&up.up].1);
    moved
        .stores
        .get_mut(&block)
        .expect("a store")
        .rehome(terms, index, to);
    if let Err(broken) = moved.stores[&block].well_formed() {
        differences.push(format!("moving {:?}: {broken}", innermost.gid));
    }
    let mut written: Vec<Written> = groups.to_vec();
    for g in &mut written {
        if g.gid == innermost.gid {
            g.up = up.up.clone();
        }
    }
    let fresh = build(terms, &written, false);
    if views_of(terms, &moved, &block, &written) != views_of(terms, &fresh, &block, &written) {
        differences.push(format!(
            "moving {:?} inside {:?} leaves views apart",
            innermost.gid, up.up
        ));
    }
}

#[test]
fn the_store_reads_and_tells_as_the_model() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/reference/store.cases");
    let text = std::fs::read_to_string(&path).expect("the store's cases (holes.sh, STORE=1)");
    let terms = Terms::default();
    let mut differences = Vec::new();
    let mut measured = Measured::default();
    let (mut states, mut views, mut cases) = (0, 0, 0);
    let mut state: Option<(Vec<Written>, Built, Built)> = None;
    let lines: Vec<&str> = text.lines().filter(|l| !l.starts_with(';')).collect();
    let mut at = 0;
    while at < lines.len() {
        let e = read::expressions(lines[at]).expect("a line").remove(0);
        at += 1;
        match e.tagged().expect("a line").0 {
            "state" => {
                states += 1;
                let groups: Vec<Written> = items(&e, "state")
                    .iter()
                    .map(|g| terms.read_group(g))
                    .collect();
                let outside_in = build(&terms, &groups, false);
                let inside_out = build(&terms, &groups, true);
                check_moves(&terms, &groups, &outside_in, &mut differences);
                state = Some((groups, outside_in, inside_out));
            }
            "view" => {
                views += 1;
                let (_, outside_in, inside_out) = state.as_ref().expect("a state");
                check_view(&terms, outside_in, &e, &mut differences);
                check_view(&terms, inside_out, &e, &mut differences);
            }
            _ => {
                cases += 1;
                let after = read::expressions(lines[at]).expect("a line").remove(0);
                at += 1;
                let (groups, outside_in, _) = state.as_ref().expect("a state");
                check_case(
                    &terms,
                    groups,
                    outside_in,
                    &e,
                    &after,
                    &mut measured,
                    &mut differences,
                );
            }
        }
        if differences.len() > 20 {
            break;
        }
    }
    let w = measured.work;
    println!(
        "{states} states, {views} views, {cases} cases; {} tells: {} equations met, {} finds, {} unions, {} meetings, {} taken apart, {} equations posted",
        measured.tells, w.equates, w.finds, w.unions, w.meetings, w.taken_apart, w.equation_tasks
    );
    assert!(
        differences.is_empty(),
        "{} differences from the model:\n{}",
        differences.len(),
        differences.join("\n")
    );
}

//! A program: what is written goes through the elaborator, and the block
//! it hands on through the kernel. What each feature found of an
//! admitted block is shown beside it.

use crate::elaborator::{Backwards, Blank, Found, Name, Named, Number, block, define, name};
use crate::engine::{Body, Cell, Cx, Language, Refusal, Stop, Term, Terms, cell, make, quote};
use crate::typing::{Admit, BaseSort, Call, Choose, Declared, Defined, Flag, Function, FunctionType, Instance, Match, Natural, Off, Read, Sort, Statements, Successor, Zero};

pub fn said(stop: Stop) -> String {
    match stop {
        Stop::Wrong(refusal) => refusal.reason.to_string(),
        Stop::Waits(_) => "it waits for what nobody told".to_string(),
        Stop::NoRule { question, about } => format!("no rule answers `{question}` for a {about}"),
        Stop::Bound(limit) => format!("stopped at a bound: {limit:?}"),
    }
}

pub fn named(text: &'static str) -> Term {
    make(Name { text })
}
/// A part under a binder whose variable is written `name`.
pub fn under(name: &'static str, body: Term) -> Body {
    Body::under(make(Named { name, body }))
}
pub fn lambda(names: &[&'static str], body: Term) -> Term {
    names.iter().rev().fold(body, |body, &name| make(Function { body: under(name, body) }))
}
pub fn apply(function: Term, arguments: &[Term]) -> Term {
    arguments.iter().fold(function, |function, &argument| make(Call { function, argument }))
}
/// `cases on { zero => zero; successor name => successor }`: the result
/// left out.
pub fn match_natural(on: Term, zero: Term, name: &'static str, successor: Term) -> Term {
    make(Match { on, result: make(Blank), zero, successor: under(name, successor) })
}
/// `pick flag { off => off; on => on }`: the result left out.
pub fn pick(flag: Term, off: Term, on: Term) -> Term {
    make(Choose { flag, result: make(Blank), off, on })
}
pub fn digits(value: u32) -> Term {
    make(Number { value })
}
/// `Type`: a sort, its level left out.
pub fn sort() -> Term {
    make(Sort { level: make(Blank) })
}
/// `function (binders) -> result`: one function, however many binders.
pub fn function(binders: &[(&'static str, Term)], result: Term) -> Term {
    let binder = |result, (at, &(name, parameter)): (usize, &(&'static str, Term))| {
        make(FunctionType { first: at == 0, parameter, result: under(name, result) })
    };
    binders.iter().enumerate().rev().fold(result, binder)
}

/// Why a block shown is not admitted.
struct Refused(String);

impl From<Stop> for Refused {
    fn from(stop: Stop) -> Refused {
        Refused(format!("the elaborator has no term: {}", said(stop)))
    }
}

/// The elaborator and the kernel, each a context of its own language.
pub struct Program<E: Language, K: Language> {
    pub elaborator: Cx<E>,
    pub kernel: Cx<K>,
}

impl<E: Language, K: Language> Program<E, K> {
    pub fn new() -> Self {
        let mut program = Program { elaborator: Cx::new(), kernel: Cx::new() };
        for (text, type_) in [("Natural", make(Natural)), ("Flag", make(Flag))] {
            let sort = program.elaborator.ask(BaseSort { of: type_ }).unwrap_or_else(|stop| panic!("`{text}` has a sort: {}", said(stop)));
            name(&mut program.elaborator, text, quote(type_, 0), sort).unwrap_or_else(|stop| panic!("`{text}` is named: {}", said(stop)));
        }
        program
    }

    /// A program over the blocks of a frozen store, whose contexts were
    /// kept with it: its names are there.
    #[allow(dead_code, reason = "offered to the cases of sharing")]
    pub fn over() -> Self {
        Program { elaborator: Cx::new(), kernel: Cx::new() }
    }

    /// Shows one block and what came of it. Where the kernel refuses it,
    /// the elaborator takes it back too.
    pub fn block(&mut self, text: &str, name: &'static str, type_: Term, body: Option<Term>) {
        let before = crate::engine::ran();
        let verdict = self.verdict(name, type_, body);
        println!("{text}\n      -> {verdict}{}", rules_run(before));
    }

    /// What came of one block.
    pub fn verdict(&mut self, name: &'static str, type_: Term, body: Option<Term>) -> String {
        let Program { elaborator, kernel } = self;
        let verdict = elaborator.attempt(|elaborator| {
            let node = define(elaborator, name, type_, body)?;
            kernel.ask(Admit { block: node }).map_err(|stop| Refused(format!("refused by the kernel: {}", said(stop))))
        });
        match verdict {
            Ok(found) => admitted(&found),
            Err(Refused(why)) => why,
        }
    }

    /// Shows one block and gives what the kernel refused of it, where it
    /// refused: its reason, with its data, and its place.
    #[allow(dead_code, reason = "offered to the features' cases")]
    pub fn refusal(&mut self, name: &'static str, type_: Term, body: Term) -> Option<Refusal> {
        let node = define(&mut self.elaborator, name, type_, Some(body)).ok()?;
        match self.kernel.ask(Admit { block: node }) {
            Err(Stop::Wrong(refusal)) => Some(refusal),
            _ => None,
        }
    }

    #[allow(dead_code, reason = "offered to the features' cases")]
    pub fn declare(&mut self, name: &'static str, type_: Term) {
        let node = define(&mut self.elaborator, name, type_, None).unwrap_or_else(|stop| panic!("`{name}` is declared: {}", said(stop)));
        self.kernel.ask(Admit { block: node }).unwrap_or_else(|stop| panic!("`{name}` is admitted: {}", said(stop)));
    }

    /// The cell of a block, by its name.
    #[allow(dead_code, reason = "offered to the features' cases")]
    pub fn cell(&mut self, name: &'static str) -> Cell {
        block(&mut self.elaborator, name).unwrap_or_else(|| panic!("`{name}` is a block"))
    }

    /// Shows the kernel a block written by hand, with no elaborator: its
    /// type and its body, given the reading of the block itself.
    #[allow(dead_code, reason = "offered to the features' cases")]
    pub fn by_hand(&mut self, text: &str, block: impl FnOnce(&mut Self, Term) -> (Term, Option<Term>)) -> Cell {
        let (cell, root) = (cell(0), cell(0));
        let before = crate::engine::ran();
        let (type_, body) = block(self, Term::reference(root));
        let node = match body {
            Some(body) => make(Defined { cell, root, type_, body }),
            None => make(Declared { cell, root, type_ }),
        };
        let verdict = match self.kernel.ask(Admit { block: node }) {
            Ok(found) => admitted(&found),
            Err(stop) => format!("refused by the kernel: {}", said(stop)),
        };
        println!("{text}\n      -> {verdict}{}", rules_run(before));
        cell
    }
}

/// How many rules ran for a block, where `COUNT_RULES` asks for it.
fn rules_run(before: u64) -> String {
    match std::env::var_os("COUNT_RULES") {
        Some(_) => format!(" [{} rules run]", crate::engine::ran() - before),
        None => String::new(),
    }
}

fn admitted(found: &[String]) -> String {
    match found {
        [] => "admitted".to_string(),
        found => format!("admitted: {}", found.join(", ")),
    }
}

/// The elaborator's own cases: what the language with no feature shows.
pub fn cases<E: Language, K: Language>() {
    let mut program = Program::<E, K>::new();
    let natural = || named("Natural");
    let blank = || make(Blank);
    println!();
    println!("== THE ELABORATOR: it types what was written, and Find. What it hands on, the kernel types again.");
    let polymorphic = || function(&[("A", sort()), ("x", named("A"))], named("A"));
    program.block("identity : function (A: Type, x: A) -> A = fn A x. x", "identity", polymorphic(), Some(lambda(&["A", "x"], named("x"))));
    println!("-- a blank, decided by comparing");
    program.block("three : Natural = identity _ 3", "three", natural(), Some(apply(named("identity"), &[blank(), digits(3)])));
    program.block(
        "ignore : function (A: Type) -> Natural = fn A. 0",
        "ignore",
        function(&[("A", sort())], natural()),
        Some(lambda(&["A"], digits(0))),
    );
    program.block("lost : Natural = ignore _", "lost", natural(), Some(apply(named("ignore"), &[blank()])));
    println!("-- an argument that cannot be elaborated until a blank is decided waits for it, and is elaborated then");
    let twice = || function(&[("F", sort()), ("f", named("F")), ("g", named("F"))], natural());
    program.declare("both", twice());
    program.declare("step", function(&[("n", natural())], natural()));
    let same = || lambda(&["y"], named("y"));
    program.block("used : Natural = both _ (fn y. y) step", "used", natural(), Some(apply(named("both"), &[blank(), same(), named("step")])));
    program.block("undecided : Natural = both _ (fn y. y) (fn z. z)", "undecided", natural(), Some(apply(named("both"), &[blank(), same(), same()])));
    println!("-- a branch knows what it took apart, for its extent: what read it is not given again outside");
    program.declare("only", function(&[("T", sort()), ("x", named("T"))], natural()));
    let cases = |on, zero, successor| match_natural(on, zero, "m", successor);
    let kind = lambda(&["n"], cases(named("n"), natural(), named("Flag")));
    program.block("kind : function (n: Natural) -> Type = fn n. cases n { zero => Natural; successor m => Flag }", "kind", function(&[("n", natural())], sort()), Some(kind));
    let written = lambda(&["n"], make(Match { on: named("n"), result: sort(), zero: natural(), successor: under("m", named("Flag")) }));
    program.block("kind written : function (n: Natural) -> Type = fn n. cases n : Type { zero => Natural; successor m => Flag }", "kind_written", function(&[("n", natural())], sort()), Some(written));
    let only_three = || apply(named("only"), &[apply(named("kind"), &[named("n")]), digits(3)]);
    let counted = || function(&[("n", natural())], natural());
    program.block("refined : function (n: Natural) -> Natural = fn n. cases n { zero => only (kind n) 3; successor m => 0 }", "refined", counted(), Some(lambda(&["n"], cases(named("n"), only_three(), digits(0)))));
    program.block("wrong branch : function (n: Natural) -> Natural = fn n. cases n { zero => 0; successor m => only (kind n) 3 }", "wrong_branch", counted(), Some(lambda(&["n"], cases(named("n"), digits(0), only_three()))));
    program.block("outside : function (n: Natural) -> Natural = fn n. only (kind n) 3", "outside", counted(), Some(lambda(&["n"], only_three())));
    let again = cases(named("n"), cases(named("n"), only_three(), digits(1)), digits(0));
    program.block("refined again : function (n: Natural) -> Natural = fn n. cases n { zero => cases n { zero => only (kind n) 3; successor m => 1 }; successor m => 0 }", "refined_again", counted(), Some(lambda(&["n"], again)));
    println!("-- a blank made outside a branch is not decided by what only the branch knows");
    let is = |a: &'static str, b: &'static str| apply(named("Is"), &[named(a), named(b)]);
    let escaping = function(
        &[
            ("Is", function(&[("a", natural()), ("b", natural())], sort())),
            ("here", function(&[("a", natural())], is("a", "a"))),
            ("holds", function(&[("a", natural()), ("p", is("a", "a"))], natural())),
            ("n", natural()),
        ],
        natural(),
    );
    let here = || apply(named("here"), &[named("n")]);
    let escape = lambda(&["Is", "here", "holds", "n"], apply(named("holds"), &[blank(), cases(named("n"), here(), here())]));
    program.block("escape : function (Is, here: (a) -> Is a a, holds: (a, p: Is a a) -> Natural, n: Natural) -> Natural = fn Is here holds n. holds _ (cases n { zero => here n; successor m => here n })", "escape", escaping, Some(escape));
    let zero_here = || apply(named("here"), &[digits(0)]);
    let first = lambda(&["Is", "here", "holds", "n"], apply(named("holds"), &[blank(), cases(named("n"), here(), zero_here())]));
    program.block("escape first : ... = fn Is here holds n. holds _ (cases n { zero => here n; successor m => here 0 })", "escape_first", escaping, Some(first));
    let last = lambda(&["Is", "here", "holds", "n"], apply(named("holds"), &[blank(), cases(named("n"), zero_here(), here())]));
    program.block("escape last : ... = fn Is here holds n. holds _ (cases n { zero => here 0; successor m => here n })", "escape_last", escaping, Some(last));
    println!("-- a bound only refuses: a definition that does not end, and a term nested deeper than the stack allows");
    program.block("forever : Natural = forever", "forever", natural(), Some(named("forever")));
    program.block("endless : Natural = only (kind forever) 3", "endless", natural(), Some(apply(named("only"), &[apply(named("kind"), &[named("forever")]), digits(3)])));
    let nested = (0..1_000_000).fold(make(Zero), |of, _| make(Successor { of }));
    program.by_hand("successor (successor (... 0)), nested 1,000,000 deep : Natural", |_, _| (make(Natural), Some(nested)));
    println!("-- a sequence is a loop: statements each read by those after it, checked with no nesting");
    let statements = |count: usize, last: Term| {
        let items: Vec<Term> = std::iter::once(make(Zero)).chain(std::iter::repeat_n(make(Successor { of: Term::variable(0) }), count - 2)).chain([last]).collect();
        make(Statements { items: Terms::of(&items) })
    };
    let next = || make(Successor { of: Term::variable(0) });
    let big = program.by_hand("x0 = 0; x1 = successor x0; ... x99999 = successor x99998 : Natural", |_, _| (make(Natural), Some(statements(100_000, next()))));
    println!("-- computing and comparing are loops: a function that calls itself 99,999 times, compared with 0");
    let count_down = lambda(&["n"], cases(named("n"), digits(0), apply(named("count_down"), &[named("m")])));
    program.block("count_down : function (n: Natural) -> Natural = fn n. cases n { zero => 0; successor m => count_down m }", "count_down", function(&[("n", natural())], natural()), Some(count_down));
    program.declare("P", function(&[("n", natural())], sort()));
    program.by_hand("down : function (p: P (count_down big)) -> P 0 = fn p. p", |program, root| {
        let mention = |cell: Cell| -> Term { make(Read { definition: Term::reference(cell), instance: make(Instance { under: root, site: crate::engine::cell(0) }) }) };
        let (p, down) = (mention(program.cell("P")), mention(program.cell("count_down")));
        let counted = make(Call { function: down, argument: mention(big) });
        let from = make(Call { function: p, argument: counted });
        let to = make(Call { function: mention(program.cell("P")), argument: make(Zero) });
        (make(FunctionType { first: true, parameter: from, result: Body::under(to) }), Some(make(Function { body: Body::under(Term::variable(0)) })))
    });
    program.by_hand("the same, its last statement `off` : Natural", |_, _| (make(Natural), Some(statements(100_000, make(Off)))));
    println!("-- Find: a term from its type alone");
    program.block(
        "constant : function (n: Natural) -> Natural = found",
        "constant",
        function(&[("n", natural())], natural()),
        Some(make(Found)),
    );
    program.block("pick : function (A: Type, x: A) -> A = fn A x. found", "pick", polymorphic(), Some(lambda(&["A", "x"], make(Found))));
    println!("-- a search decides no blank: comparing is told so by context that flows down, and after it decides again");
    let searched = || lambda(&["n"], apply(named("identity"), &[blank(), make(Found)]));
    program.block("searched : function (n: Natural) -> Natural = fn n. identity _ found", "searched", function(&[("n", natural())], natural()), Some(searched()));
    program.block("after : Natural = identity _ 3", "after", natural(), Some(apply(named("identity"), &[blank(), digits(3)])));
    println!("-- an elaborator that is wrong: the kernel refuses what it hands on");
    let backwards = || make(Backwards { function: apply(named("identity"), &[natural()]), argument: digits(3) });
    program.block("wrong : Natural = identity Natural 3, written with the two exchanged", "wrong", natural(), Some(backwards()));
    println!("-- a refusal is data: the engine places it at the term whose question refused");
    let place = program.refusal("again", natural(), backwards()).and_then(|refusal| refusal.place);
    println!("the same, again\n      -> refused at a {}", place.map_or("place not known", Term::name));
}

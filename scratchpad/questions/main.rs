//! A prototype of the compiler's rules as plain functions that answer a
//! closed list of questions: `rustc --edition 2024 -O main.rs && ./main`.
//!
//! `engine.rs` is what every law shares. `kernel.rs` says what is valid,
//! with three questions. `elaborator.rs` says how to arrive at a term,
//! with the same three and one more. `levels.rs` and `usage.rs` are
//! states of the laws' own: universe levels and the count of uses, as
//! `language/theory.md` has them. `direct.rs` is a checker with no rules,
//! to measure against.

mod direct;
mod elaborator;
mod engine;
mod kernel;
mod levels;
mod usage;

use std::rc::Rc;
use std::time::Instant;

use elaborator::{Apply, Arrow, Backwards, Blank, Cases, Either, Elaborator, Found, Lambda, Name, Number, Pick, Universe};
use engine::{Body, Cell, Comparing, Context, Engine, Equal, Got, Rule, Step, Stop, Term, Type, Value, Written, asked, cell, make, write};
use kernel::{Call, Definition, Function, FunctionType, Kernel, Natural, Read, Sort, Zero, admit};
use levels::{Instance, Least, Level, Lowest};
use usage::{Class, Kind};

fn said(stop: Stop) -> String {
    match stop {
        Stop::Wrong(why) => why.to_string(),
        Stop::Waits(cell) => format!("it waits for {cell:?}"),
        Stop::NoRule { question, about } => format!("no rule to {question} a {about}"),
        Stop::TooDeep => "too deep".to_string(),
    }
}

fn engine() -> Engine {
    let built =
        Engine::new(kernel::steps()).and_then(|engine| engine.law(kernel::rules())).and_then(|engine| engine.law(elaborator::rules()));
    built.unwrap_or_else(|faults| panic!("the rules are refused: {:?}", faults.0))
}

// ------------------------------------------------------- what is written

fn name(text: &'static str) -> Written {
    write(Name { text })
}
fn lambda(names: &[&'static str], body: Written) -> Written {
    names.iter().rev().fold(body, |body, &name| write(Lambda { name, body }))
}
fn apply(function: Written, arguments: &[Written]) -> Written {
    arguments.iter().fold(function, |function, &argument| write(Apply { function, argument }))
}
fn digits(value: u32) -> Written {
    write(Number { value })
}
fn sort(class: Option<Class>) -> Written {
    write(Universe { class, lowest: false })
}
/// `function (binders) -> result`: one function, however many binders.
fn function(binders: &[(&'static str, Option<Class>, Written)], result: Written) -> Written {
    let binder = |result, (at, &(name, mark, parameter)): (usize, &(&'static str, Option<Class>, Written))| {
        write(Arrow { name, mark, first: at == 0, ghost: false, parameter, result })
    };
    binders.iter().enumerate().rev().fold(result, binder)
}

/// A program: what is written goes through the elaborator, and what the
/// elaborator hands on through the kernel.
#[derive(Default)]
struct Program {
    elaborator: Context<Elaborator>,
    kernel: Context<Kernel>,
}

impl Program {
    fn new() -> Program {
        let mut program = Program::default();
        elaborator::name(&mut program.elaborator, "Natural", make(Natural), make(Sort { class: None, level: make(Lowest) }));
        elaborator::name(&mut program.elaborator, "Flag", make(kernel::Flag), make(Sort { class: Some(Class::Free), level: make(Lowest) }));
        program
    }

    /// Shows one block and what came of it. Where the kernel refuses it,
    /// the elaborator takes it back too.
    fn block(&mut self, text: &str, name: &'static str, type_: Written, body: Option<Written>) {
        let Program { elaborator, kernel } = self;
        let verdict = elaborator.attempt(|elaborator| {
            let definition =
                elaborator::define(elaborator, name, type_, body).map_err(|stop| format!("the elaborator has no term: {}", said(stop)))?;
            let admitted = admit(kernel, definition).map_err(|stop| format!("refused by the kernel: {}", said(stop)))?;
            Ok(format!("admitted: {} facts of levels, {} levels raised, {} events", admitted.edges, admitted.raised, admitted.events))
        });
        println!("{text}\n      -> {}", verdict.unwrap_or_else(|refused: String| refused));
    }

    fn declare(&mut self, name: &'static str, type_: Written) {
        let declared =
            elaborator::define(&mut self.elaborator, name, type_, None).and_then(|definition| admit(&mut self.kernel, definition));
        declared.unwrap_or_else(|stop| panic!("`{name}` is declared: {}", said(stop)));
    }

    /// Shows the kernel a block written by hand, with no elaborator.
    fn by_hand(&mut self, text: &str, block: impl FnOnce(&Context<Elaborator>, Term) -> (Term, Option<Term>)) {
        let (cell, root) = (cell(0), cell(0));
        let (type_, body) = block(&self.elaborator, Term::reference(root));
        let verdict = match admit(&mut self.kernel, Definition { cell, root, type_, body, ranks: Box::new(Least::default()) }) {
            Ok(_) => "admitted".to_string(),
            Err(stop) => format!("refused by the kernel: {}", said(stop)),
        };
        println!("{text}\n      -> {verdict}");
    }
}

// ------------------------------------------------------------------ levels

fn the_levels() {
    let mut program = Program::new();
    let type_ = || sort(None);
    println!("== UNIVERSE LEVELS: nobody writes one; a block is polymorphic in its levels as one");
    println!("-- two mentions of a block read it at levels of their own (tests/levels/basics.lus)");
    program.block("Z : Type = Type", "Z", type_(), Some(type_()));
    program.block("W : Z = Z", "W", name("Z"), Some(name("Z")));
    program.by_hand("the same W, with its two mentions of Z at one site: one reading, so one level", |elaborator, root| {
        let z = Term::reference(elaborator::block(elaborator, "Z").expect("Z is a block"));
        let mention: Term = make(Read { definition: z, instance: make(Instance { under: root, site: 1 }) });
        (mention, Some(mention))
    });
    program.by_hand("a `Type` that is its own type: one site in the sort and in its type", |_, root| {
        let own: Term = make(Sort { class: None, level: make(Level { instance: root, site: 1 }) });
        (own, Some(own))
    });

    println!("-- a type at a level is a type at every level above, through an instance");
    let polymorphic = function(&[("A", None, type_()), ("x", None, name("A"))], name("A"));
    program.block("identity : function (A: Type, x: A) -> A = fn A x. x", "identity", polymorphic, Some(lambda(&["A", "x"], name("x"))));
    program.block("lifted : Type = identity Type Type", "lifted", type_(), Some(apply(name("identity"), &[type_(), type_()])));
    program.block(
        "Same : function (A: Type) -> Type = fn A. A",
        "Same",
        function(&[("A", None, type_())], type_()),
        Some(lambda(&["A"], name("A"))),
    );
    program.block("S : Type = Same Type", "S", type_(), Some(apply(name("Same"), &[type_()])));
    program.block("inside : S = Same S", "inside", name("S"), Some(apply(name("Same"), &[name("S")])));

    println!("-- the lowest level: a value of a sort marked `lowest` holds no type");
    let lowest = write(Universe { class: None, lowest: true });
    program.declare("Keep", function(&[("T", None, lowest)], type_()));
    program.block("kept : Type = Keep Natural", "kept", type_(), Some(apply(name("Keep"), &[name("Natural")])));
    program.block("held : Type = Keep Type   (tests/levels/lowest.lus)", "held", type_(), Some(apply(name("Keep"), &[type_()])));
}

// ----------------------------------------------------- classes and counts

fn the_classes() {
    use Class::{Free, Ghost, Linear, Tracked};
    let mut program = Program::new();
    let (word, token) = (|| name("Word"), || name("Token"));
    program.declare("Word", sort(Some(Free)));
    program.declare("Token", sort(Some(Tracked)));
    program.declare("word", word());
    program.declare("take", function(&[("token", None, token())], word()));
    program.declare("both", function(&[("first", None, token()), ("second", None, token())], word()));
    program.declare("keep", function(&[("value", None, word())], word()));
    program.declare("two", function(&[("first", None, word()), ("second", None, word())], word()));
    program.declare("About", function(&[("token", None, token())], sort(Some(Ghost))));

    println!();
    println!("== CLASSES AND THE COUNT: the class comes from the type; the rules only write events, and the count is one replay");
    println!("-- a token is used exactly once (tests/usage/count_errors.lus)");
    let spends = || function(&[("t", None, token())], word());
    program.block(
        "once : function (t: Token) -> Word = fn t. take t",
        "once",
        spends(),
        Some(lambda(&["t"], apply(name("take"), &[name("t")]))),
    );
    program.block(
        "double : function (t: Token) -> Word = fn t. both t t",
        "double",
        spends(),
        Some(lambda(&["t"], apply(name("both"), &[name("t"), name("t")]))),
    );
    program.block("lost : function (t: Token) -> Word = fn t. word", "lost", spends(), Some(lambda(&["t"], name("word"))));

    println!("-- a type sees the erased fragment: a moved token may stand in a type (tests/usage/counts.lus, `measure`)");
    let measured = function(&[("t", None, token()), ("about", None, apply(name("About"), &[name("t")]))], word());
    program.block(
        "measure : function (t: Token, about: About t) -> Word = fn t about. take t",
        "measure",
        measured,
        Some(lambda(&["t", "about"], apply(name("take"), &[name("t")]))),
    );

    println!("-- a type whose class is not known counts as used once in the generic body, and each call reads the class it gives");
    let generic = function(&[("T", None, sort(None)), ("value", None, name("T"))], name("T"));
    program.block(
        "identity : function (T: Type, value: T) -> T = fn T value. value",
        "identity",
        generic,
        Some(lambda(&["T", "value"], name("value"))),
    );
    let pairs = function(
        &[
            ("T", None, sort(None)),
            ("pair", None, function(&[("a", None, name("T")), ("b", None, name("T"))], name("T"))),
            ("value", None, name("T")),
        ],
        name("T"),
    );
    program.block(
        "twice : function (T: Type, pair: function (a: T, b: T) -> T, value: T) -> T = fn T pair value. pair value value",
        "twice",
        pairs,
        Some(lambda(&["T", "pair", "value"], apply(name("pair"), &[name("value"), name("value")]))),
    );
    let through = |type_: Written, value: Written| apply(name("identity"), &[type_, value]);
    let copies = lambda(&["w"], apply(name("two"), &[through(word(), name("w")), name("w")]));
    program.block(
        "copied : function (w: Word) -> Word = fn w. two (identity Word w) w",
        "copied",
        function(&[("w", None, word())], word()),
        Some(copies),
    );
    let moves = lambda(&["t"], apply(name("both"), &[through(token(), name("t")), name("t")]));
    program.block("moved : function (t: Token) -> Word = fn t. both (identity Token t) t", "moved", spends(), Some(moves));

    println!("-- a mark on a binder says how the binder holds its value (tests/usage/path_errors.lus `copy`, erased_errors.lus `a`)");
    let marked = |mark| function(&[("w", Some(mark), word())], word());
    let kept = || lambda(&["w"], apply(name("keep"), &[name("w")]));
    program.block("copy : function (w: linear Word) -> Word = fn w. keep w", "copy", marked(Linear), Some(kept()));
    program.block("shows : function (w: ghost Word) -> Word = fn w. keep w", "shows", marked(Ghost), Some(kept()));
    let glance = function(&[("seen", Some(Ghost), word()), ("w", None, word())], word());
    program.block(
        "glance : function (seen: ghost Word, w: Word) -> Word = fn seen w. w",
        "glance",
        glance,
        Some(lambda(&["seen", "w"], name("w"))),
    );

    println!("-- the branches of a match use the same (tests/usage/counts.lus `choose`, count_errors.lus `uneven`)");
    let chooses = || function(&[("flag", None, name("Flag")), ("t", None, token())], word());
    let taken = || apply(name("take"), &[name("t")]);
    let picks = |on: Written| lambda(&["flag", "t"], write(Pick { flag: name("flag"), off: taken(), on }));
    program.block(
        "choose : function (flag: Flag, t: Token) -> Word = fn flag t. pick flag { off => take t; on => take t }",
        "choose",
        chooses(),
        Some(picks(taken())),
    );
    program.block(
        "uneven : function (flag: Flag, t: Token) -> Word = fn flag t. pick flag { off => take t; on => word }",
        "uneven",
        chooses(),
        Some(picks(name("word"))),
    );

    println!("-- what a function is at runtime comes from its binders and its result (tests/usage/erased.lus, erased_errors.lus `d`)");
    let natural = || name("Natural");
    let twice = apply(name("double_of"), &[name("m")]);
    let doubles = lambda(&["n"], write(Cases { on: name("n"), zero: digits(0), name: "m", successor: twice }));
    program.block("double_of : function (n: Natural) -> Natural = fn n. cases n { zero => 0; successor m => double_of m }   (erased: a match on what is not in the program)", "double_of", function(&[("n", None, natural())], natural()), Some(doubles));
    let peeks = lambda(&["n", "w"], write(Cases { on: name("n"), zero: name("w"), name: "m", successor: name("w") }));
    program.block(
        "peek : function (n: Natural, w: Word) -> Word = fn n w. cases n { zero => w; successor m => w }   (it runs)",
        "peek",
        function(&[("n", None, natural()), ("w", None, word())], word()),
        Some(peeks),
    );
    program.by_hand("a function type from Token to Word that states it is erased", |elaborator, root| {
        let mention = |name: &str, site| -> Term {
            make(Read {
                definition: Term::reference(elaborator::block(elaborator, name).expect("a block")),
                instance: make(Instance { under: root, site }),
            })
        };
        let stated: Term = make(FunctionType {
            kind: Kind::Erased,
            first: true,
            mark: None,
            parameter: mention("Token", 1),
            result: Body::under(mention("Word", 2)),
        });
        (stated, None)
    });

    println!("-- an argument for a binder of a marked sort has a class the sort holds, at each call (tests/usage/class_errors.lus)");
    program.declare("only_free", function(&[("T", Some(Free), sort(Some(Free)))], sort(None)));
    program.block("fits : Type = only_free Word", "fits", sort(None), Some(apply(name("only_free"), &[word()])));
    program.block("misfit : Type = only_free Token", "misfit", sort(None), Some(apply(name("only_free"), &[token()])));
}

// ---------------------------------------------------------- the elaborator

fn the_elaborator() {
    let mut program = Program::new();
    let natural = || name("Natural");
    let blank = || write(Blank);
    let type_ = || sort(None);
    println!();
    println!("== THE ELABORATOR: the same three questions its way, and Find. What it hands on, the kernel types again.");
    let polymorphic = || function(&[("A", None, type_()), ("x", None, name("A"))], name("A"));
    program.block("identity : function (A: Type, x: A) -> A = fn A x. x", "identity", polymorphic(), Some(lambda(&["A", "x"], name("x"))));
    println!("-- a blank, decided by comparing");
    program.block("three : Natural = identity _ 3", "three", natural(), Some(apply(name("identity"), &[blank(), digits(3)])));
    program.block(
        "ignore : function (A: Type) -> Natural = fn A. 0",
        "ignore",
        function(&[("A", None, type_())], natural()),
        Some(lambda(&["A"], digits(0))),
    );
    program.block("lost : Natural = ignore _", "lost", natural(), Some(apply(name("ignore"), &[blank()])));
    println!("-- Find: a term from its type alone");
    program.block(
        "constant : function (n: Natural) -> Natural = found",
        "constant",
        function(&[("n", None, natural())], natural()),
        Some(write(Found)),
    );
    program.block("pick : function (A: Type, x: A) -> A = fn A x. found", "pick", polymorphic(), Some(lambda(&["A", "x"], write(Found))));
    println!("-- a try that fails is taken back whole");
    let same = function(&[("A", None, type_()), ("x", Some(Class::Ghost), name("A")), ("y", Some(Class::Ghost), name("A"))], natural());
    program.block(
        "same : function (A: Type, x: ghost A, y: ghost A) -> Natural = fn A x y. 0",
        "same",
        same,
        Some(lambda(&["A", "x", "y"], digits(0))),
    );
    let first = apply(name("same"), &[blank(), digits(0), type_()]);
    program.block("tried : Natural = either (same _ 0 Type) 2", "tried", natural(), Some(write(Either { first, second: digits(2) })));
    println!("-- a comparison that waits for a blank is made when the blank is decided");
    let family = || function(&[("n", None, natural())], type_());
    let kind = lambda(
        &["n"],
        write(Cases { on: name("n"), zero: natural(), name: "m", successor: function(&[("x", None, natural())], natural()) }),
    );
    program.block(
        "kind : function (n: Natural) -> Type = fn n. cases n { zero => Natural; successor m => function (x: Natural) -> Natural }",
        "kind",
        family(),
        Some(kind),
    );
    let ghost = Some(Class::Ghost);
    let takes = function(
        &[
            ("P", None, family()),
            ("n", None, natural()),
            ("k", ghost, apply(name("kind"), &[name("n")])),
            ("p", ghost, apply(name("P"), &[name("n")])),
        ],
        natural(),
    );
    program.block(
        "takes : function (P: function (n: Natural) -> Type, n: Natural, k: ghost kind n, p: ghost P n) -> Natural = fn P n k p. 0",
        "takes",
        takes,
        Some(lambda(&["P", "n", "k", "p"], digits(0))),
    );
    let waited = function(&[("P", None, family()), ("p", ghost, apply(name("P"), &[digits(0)]))], natural());
    let waits = lambda(&["P", "p"], apply(name("takes"), &[name("P"), blank(), digits(0), name("p")]));
    program.block(
        "waited : function (P: function (n: Natural) -> Type, p: ghost P 0) -> Natural = fn P p. takes P _ 0 p",
        "waited",
        waited,
        Some(waits),
    );
    println!("-- an elaborator that is wrong: the kernel refuses what it hands on");
    let backwards = write(Backwards { function: apply(name("identity"), &[natural()]), argument: digits(3) });
    program.block("wrong : Natural = identity Natural 3, written with the two exchanged", "wrong", natural(), Some(backwards));
}

// ------------------------------------------------- rules that are refused

fn the_faults() {
    fn types_zero(_: Type<Zero>, _: &mut Context<Kernel>) -> Got<Value> {
        Ok(make(Natural))
    }
    fn zero_and_other(_: Equal<Zero, Value>, _: &mut Comparing<Kernel>) -> Got<()> {
        Ok(())
    }
    fn other_and_natural(_: Equal<Value, Natural>, _: &mut Comparing<Kernel>) -> Got<()> {
        Ok(())
    }
    fn call_of_anything(step: Step<Call<Value>, Value>) -> Value {
        step.made
    }
    let refused = |rules: Vec<Rule<Kernel>>| match Engine::new(kernel::steps()).and_then(|engine| engine.law(rules)) {
        Ok(_) => "built".to_string(),
        Err(faults) => faults.0.join("; "),
    };
    println!();
    println!("== RULES THAT CANNOT STAND are refused when the engine is built");
    println!("{}", refused(vec![Type::rule(types_zero), Type::rule(types_zero)]));
    println!("{}", refused(vec![Equal::rule(zero_and_other), Equal::rule(other_and_natural)]));
    println!("{}", Engine::new(vec![Step::rule(call_of_anything)]).err().map_or("built".to_string(), |faults| faults.0.join("; ")));
}

// ---------------------------------------------------------------- how fast

/// What builds the same term for the rules and for the direct checker.
trait Builds {
    type Term: Clone;
    fn variable(&mut self, index: u32) -> Self::Term;
    fn constant(&mut self, name: usize) -> Self::Term;
    fn call(&mut self, function: Self::Term, argument: Self::Term) -> Self::Term;
    fn function(&mut self, parameter: Self::Term, body: Self::Term) -> Self::Term;
    /// The type of one function of these binders.
    fn function_type(&mut self, parameters: &[Self::Term], result: Self::Term) -> Self::Term;
    fn natural(&mut self) -> Self::Term;
    fn zero(&mut self) -> Self::Term;
}

struct Direct;

impl Builds for Direct {
    type Term = Rc<direct::Term>;
    fn variable(&mut self, index: u32) -> Self::Term {
        Rc::new(direct::Term::Variable(index))
    }
    fn constant(&mut self, name: usize) -> Self::Term {
        Rc::new(direct::Term::Constant(name))
    }
    fn call(&mut self, function: Self::Term, argument: Self::Term) -> Self::Term {
        Rc::new(direct::Term::Call(function, argument))
    }
    fn function(&mut self, parameter: Self::Term, body: Self::Term) -> Self::Term {
        Rc::new(direct::Term::Function(parameter, body))
    }
    fn function_type(&mut self, parameters: &[Self::Term], result: Self::Term) -> Self::Term {
        parameters.iter().rev().fold(result, |result, parameter| Rc::new(direct::Term::FunctionType(parameter.clone(), result)))
    }
    fn natural(&mut self) -> Self::Term {
        Rc::new(direct::Term::Natural)
    }
    fn zero(&mut self) -> Self::Term {
        Rc::new(direct::Term::Zero)
    }
}

/// Terms of the kernel. Every function here is over natural numbers, so
/// it is erased; a constant is read at one site.
struct Ruled {
    root: Cell,
    constants: Vec<Cell>,
}

impl Builds for Ruled {
    type Term = Term;
    fn variable(&mut self, index: u32) -> Term {
        Term::variable(index)
    }
    fn constant(&mut self, name: usize) -> Term {
        let instance = make(Instance { under: Term::reference(self.root), site: name as u32 + 1 });
        make(Read { definition: Term::reference(self.constants[name]), instance })
    }
    fn call(&mut self, function: Term, argument: Term) -> Term {
        make(Call { function, argument })
    }
    fn function(&mut self, _: Term, body: Term) -> Term {
        make(Function { body: Body::under(body) })
    }
    fn function_type(&mut self, parameters: &[Term], result: Term) -> Term {
        let binder = |result, (at, &parameter): (usize, &Term)| {
            make(FunctionType { kind: Kind::Erased, first: at == 0, mark: None, parameter, result: Body::under(result) })
        };
        parameters.iter().enumerate().rev().fold(result, binder)
    }
    fn natural(&mut self) -> Term {
        make(Natural)
    }
    fn zero(&mut self) -> Term {
        make(Zero)
    }
}

/// `both left right` over leaves that are each different: under one
/// `both`, sixteen functions and sixteen numbers, a leaf is three of the
/// functions called on one of the numbers, chosen by its place.
fn tree<B: Builds>(builds: &mut B, depth: u32, place: &mut u32) -> B::Term {
    if depth == 0 {
        let mut leaf = builds.variable(15 - (*place & 15));
        for digit in 1..4 {
            let function = builds.variable(31 - (*place >> (4 * digit) & 15));
            leaf = builds.call(function, leaf);
        }
        *place += 1;
        return leaf;
    }
    let (left, right) = (tree(builds, depth - 1, place), tree(builds, depth - 1, place));
    let both = builds.variable(32);
    let half = builds.call(both, left);
    builds.call(half, right)
}

/// The tree with its variables bound, and its type.
fn bound<B: Builds>(builds: &mut B, depth: u32) -> (B::Term, B::Term) {
    let natural = builds.natural();
    let one = builds.function_type(&[natural.clone()], natural.clone());
    let two = builds.function_type(&[natural.clone(), natural.clone()], natural.clone());
    let parameters: Vec<B::Term> =
        [two].into_iter().chain(std::iter::repeat_n(one, 16)).chain(std::iter::repeat_n(natural.clone(), 16)).collect();
    let body = tree(builds, depth, &mut 0);
    let term = parameters.iter().rev().fold(body, |body, parameter| builds.function(parameter.clone(), body));
    (term, builds.function_type(&parameters, natural))
}

/// One part drawn once and used twice at each of `depth` floors.
fn shared<B: Builds>(builds: &mut B, depth: u32) -> B::Term {
    let mut term = builds.zero();
    for _ in 0..depth {
        let both = builds.constant(0);
        let half = builds.call(both, term.clone());
        term = builds.call(half, term);
    }
    term
}

/// `both : function (a: Natural, b: Natural) -> Natural = fn a b. a`.
fn both<B: Builds>(builds: &mut B) -> (B::Term, B::Term) {
    let natural = builds.natural();
    let type_ = builds.function_type(&[natural.clone(), natural.clone()], natural.clone());
    let first = builds.variable(1);
    let inner = builds.function(natural.clone(), first);
    (builds.function(natural, inner), type_)
}

fn best(times: u32, mut run: impl FnMut() -> f64) -> f64 {
    (0..times).map(|_| run()).fold(f64::MAX, f64::min)
}

fn timed(run: impl FnOnce() -> bool) -> f64 {
    let start = Instant::now();
    assert!(run(), "the term measured is valid");
    start.elapsed().as_secs_f64()
}

fn the_speed() {
    println!();
    println!("== SPEED against a checker written directly (the best of 5 runs; the direct one keeps no levels, no classes and no log)");
    let nothing = direct::Constants(Vec::new());
    let (term, type_) = bound(&mut Direct, 14);
    let direct_time = best(5, || {
        timed(|| {
            let mut context = direct::Context::new(&nothing);
            let type_ = direct::value(&type_, &None, &nothing);
            context.check(&term, &type_).is_ok()
        })
    });
    let (mut questions, mut events, mut building) = (0, 0, 0.0);
    let rules_time = best(5, || {
        engine().run(|| {
            let start = Instant::now();
            let (block, root) = (cell(0), cell(0));
            let (body, type_) = bound(&mut Ruled { root, constants: Vec::new() }, 14);
            building = start.elapsed().as_secs_f64();
            let mut kernel = Context::<Kernel>::default();
            let definition = Definition { cell: block, root, type_, body: Some(body), ranks: Box::new(Least::default()) };
            let time = timed(|| {
                admit(&mut kernel, definition).is_ok_and(|admitted| {
                    events = admitted.events;
                    true
                })
            });
            questions = asked();
            time
        })
    });
    println!(
        "81,918 calls in a tree, no part drawn twice: direct {:.1} ms, rules {:.1} ms ({:.1}x), {} questions, {:.0} ns each, {} events replayed; the term is built in {:.1} ms",
        direct_time * 1e3,
        rules_time * 1e3,
        rules_time / direct_time,
        questions,
        rules_time * 1e9 / questions as f64,
        events,
        building * 1e3
    );

    let (both_body, both_type) = both(&mut Direct);
    let constants = direct::Constants(vec![(direct::value(&both_type, &None, &nothing), direct::value(&both_body, &None, &nothing))]);
    let term = shared(&mut Direct, 20);
    let direct_time = best(3, || {
        timed(|| {
            let mut context = direct::Context::new(&constants);
            context.check(&term, &Rc::new(direct::Value::Natural)).is_ok()
        })
    });
    let rules_time = best(3, || {
        engine().run(|| {
            let mut kernel = Context::<Kernel>::default();
            let (block, root) = (cell(0), cell(0));
            let (body, type_) = both(&mut Ruled { root, constants: Vec::new() });
            assert!(
                admit(&mut kernel, Definition { cell: block, root, type_, body: Some(body), ranks: Box::new(Least::default()) }).is_ok()
            );
            let (user, root) = (cell(0), cell(0));
            let body = shared(&mut Ruled { root, constants: vec![block] }, 20);
            let definition = Definition { cell: user, root, type_: make(Natural), body: Some(body), ranks: Box::new(Least::default()) };
            let time = timed(|| admit(&mut kernel, definition).is_ok());
            questions = asked();
            time
        })
    });
    println!(
        "one part drawn once and used 1,048,576 times: direct {:.1} ms, rules {:.3} ms, {} questions",
        direct_time * 1e3,
        rules_time * 1e3,
        questions
    );
}

fn main() {
    let run = || {
        engine().run(the_levels);
        engine().run(the_classes);
        engine().run(the_elaborator);
        the_faults();
        the_speed();
    };
    std::thread::Builder::new().stack_size(1 << 28).spawn(run).unwrap().join().unwrap();
}

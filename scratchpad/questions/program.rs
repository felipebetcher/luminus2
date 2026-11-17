//! A program: what is written goes through the elaborator, and the block
//! it hands on through the kernel. What each feature found of an
//! admitted block is shown beside it.

use crate::elaborator::{
    Apply, Arrow, Backwards, Blank, Elaborate, Elaborates, Found, Lambda, Name, Number, Universe, block, define, name,
};
use crate::engine::{Cell, Context, Language, Stop, Term, Written, cell, make, write};
use crate::typing::{BaseSort, Declared, Defined, Flag, Natural, Type};

pub fn said(stop: Stop) -> String {
    match stop {
        Stop::Wrong(why) => why.to_string(),
        Stop::Waits(cell) => format!("it waits for {cell:?}"),
        Stop::NoRule { question, about } => format!("no rule to {question} a {about}"),
        Stop::TooDeep => "too deep".to_string(),
    }
}

pub fn named(text: &'static str) -> Written {
    write(Name { text })
}
pub fn lambda(names: &[&'static str], body: Written) -> Written {
    names.iter().rev().fold(body, |body, &name| write(Lambda { name, body }))
}
pub fn apply(function: Written, arguments: &[Written]) -> Written {
    arguments.iter().fold(function, |function, &argument| write(Apply { function, argument }))
}
pub fn digits(value: u32) -> Written {
    write(Number { value })
}
pub fn sort() -> Written {
    write(Universe)
}
/// `function (binders) -> result`: one function, however many binders.
pub fn function(binders: &[(&'static str, Written)], result: Written) -> Written {
    let binder =
        |result, (at, &(name, parameter)): (usize, &(&'static str, Written))| write(Arrow { name, first: at == 0, parameter, result });
    binders.iter().enumerate().rev().fold(result, binder)
}

/// The elaborator and the kernel, each a context of its own language.
pub struct Program<E: Elaborates<Host = Elaborate>, K: Language<Host = Type>> {
    pub elaborator: Context<E>,
    pub kernel: Context<K>,
}

impl<E: Elaborates<Host = Elaborate>, K: Language<Host = Type>> Program<E, K> {
    pub fn new() -> Self {
        let mut program = Program { elaborator: Context::new(), kernel: Context::new() };
        for (text, type_) in [("Natural", make(Natural)), ("Flag", make(Flag))] {
            let sort = program.elaborator.ask(BaseSort { of: type_ }).unwrap_or_else(|stop| panic!("`{text}` has a sort: {}", said(stop)));
            name(&mut program.elaborator, text, make_term(type_), sort);
        }
        program
    }

    /// Shows one block and what came of it. Where the kernel refuses it,
    /// the elaborator takes it back too.
    pub fn block(&mut self, text: &str, name: &'static str, type_: Written, body: Option<Written>) {
        let Program { elaborator, kernel } = self;
        let verdict = elaborator.attempt(|elaborator| {
            let node = define(elaborator, name, type_, body).map_err(|stop| format!("the elaborator has no term: {}", said(stop)))?;
            let found = kernel.check(node).map_err(|stop| format!("refused by the kernel: {}", said(stop)))?;
            Ok(admitted(&found))
        });
        println!("{text}\n      -> {}", verdict.unwrap_or_else(|refused: String| refused));
    }

    #[allow(dead_code, reason = "offered to the features' cases")]
    pub fn declare(&mut self, name: &'static str, type_: Written) {
        let node = define(&mut self.elaborator, name, type_, None).unwrap_or_else(|stop| panic!("`{name}` is declared: {}", said(stop)));
        self.kernel.check(node).unwrap_or_else(|stop| panic!("`{name}` is admitted: {}", said(stop)));
    }

    /// The cell of a block, by its name.
    #[allow(dead_code, reason = "offered to the features' cases")]
    pub fn cell(&mut self, name: &'static str) -> Cell {
        block(&mut self.elaborator, name).unwrap_or_else(|| panic!("`{name}` is a block"))
    }

    /// Shows the kernel a block written by hand, with no elaborator: its
    /// type and its body, given the reading of the block itself.
    #[allow(dead_code, reason = "offered to the features' cases")]
    pub fn by_hand(&mut self, text: &str, block: impl FnOnce(&mut Self, Term) -> (Term, Option<Term>)) {
        let (cell, root) = (cell(0), cell(0));
        let (type_, body) = block(self, Term::reference(root));
        let node = match body {
            Some(body) => make(Defined { cell, root, type_, body }),
            None => make(Declared { cell, root, type_ }),
        };
        let verdict = match self.kernel.check(node) {
            Ok(_) => "admitted".to_string(),
            Err(stop) => format!("refused by the kernel: {}", said(stop)),
        };
        println!("{text}\n      -> {verdict}");
    }
}

fn admitted(found: &[String]) -> String {
    match found {
        [] => "admitted".to_string(),
        found => format!("admitted: {}", found.join(", ")),
    }
}

/// A value of a type the language gives, as the term that is it.
fn make_term(value: crate::engine::Value) -> Term {
    crate::engine::quote(value, 0)
}

/// The elaborator's own cases: what the language with no feature shows.
pub fn cases<E: Elaborates<Host = Elaborate>, K: Language<Host = Type>>() {
    let mut program = Program::<E, K>::new();
    let natural = || named("Natural");
    let blank = || write(Blank);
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
    println!("-- Find: a term from its type alone");
    program.block(
        "constant : function (n: Natural) -> Natural = found",
        "constant",
        function(&[("n", natural())], natural()),
        Some(write(Found)),
    );
    program.block("pick : function (A: Type, x: A) -> A = fn A x. found", "pick", polymorphic(), Some(lambda(&["A", "x"], write(Found))));
    println!("-- an elaborator that is wrong: the kernel refuses what it hands on");
    let backwards = write(Backwards { function: apply(named("identity"), &[natural()]), argument: digits(3) });
    program.block("wrong : Natural = identity Natural 3, written with the two exchanged", "wrong", natural(), Some(backwards));
}

//! Generative calls: a call that gives a new value each time it is
//! written, and the same value each time that one call is opened. Each
//! call written carries a site, a cell made for it, as a mention of a
//! block does: two sites are two values, and one site read twice is one
//! value. The engine needs nothing for it: a site is data of the piece.
//!
//! Time: nothing beyond the pieces.

use crate::classes::{Count, Counted};
use crate::engine::{App, Cell, Cx, Got, Kind, Language, Parts, Phase, Rules, Term, cell, make};
use crate::program::{Program, function, named, sort};
use crate::typing::{Call, Instance, Natural, Read, Type, Typed};

/// A new value: one for each site a call is written at.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Fresh {
    pub site: Cell,
}

impl<P: Phase> Kind<P> for Fresh {
    const NAME: &'static str = "fresh";
    type In<Q: Phase> = Fresh;
    fn map<Q: Phase>(self, _: &mut impl Parts<P, Q>) -> Fresh {
        self
    }
}

fn type_of_fresh<L: Language>(_: Type, fresh: Fresh, _: &mut Cx<L>) -> Typed<Fresh> {
    Ok((fresh, make(Natural)))
}

fn count_fresh<L: Language>(_: Count, _: Fresh, _: &mut Cx<L>) -> Got<Counted> {
    Ok(Counted::Nothing)
}

/// Generative calls in the kernel.
pub fn kernel<L: Language>(app: App<L, impl Rules<L>>) -> App<L, impl Rules<L>> {
    app.by_parts(type_of_fresh).answer(count_fresh)
}

/// What the cases of generative calls show.
pub fn cases<E: Language, K: Language>() {
    let mut program = Program::<E, K>::new();
    println!();
    println!("== GENERATIVE CALLS: a new value for each call written, one value for one call opened twice");
    program.declare("Is", function(&[("a", named("Natural")), ("b", named("Natural"))], sort()));
    program.declare("here", function(&[("a", named("Natural"))], crate::program::apply(named("Is"), &[named("a"), named("a")])));
    let (is, here) = (program.cell("Is"), program.cell("here"));
    let mut block = |text: &str, two: bool| {
        program.by_hand(text, |_, root| {
            let mention = |cell: Cell| -> Term { make(Read { definition: Term::reference(cell), instance: make(Instance { under: root, site: crate::engine::cell(0) }) }) };
            let first = make(Fresh { site: cell(0) });
            let second = if two { make(Fresh { site: cell(0) }) } else { first };
            let type_ = make(Call { function: make(Call { function: mention(is), argument: first }), argument: second });
            (type_, Some(make(Call { function: mention(here), argument: first })))
        });
    };
    block("same : Is a a = here a, where a = alloc ()", false);
    block("two : Is a b = here a, where a = alloc () and b = alloc ()", true);
}

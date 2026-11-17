//! A universe with one sort: `Type` is a type of itself. It answers what
//! typing asks of sorts, for the language with no levels.

use crate::elaborator::{Elaborate, Elaborated, Universe};
use crate::engine::{Context, Feature, Got, Parts, Phase, Shaped, Value, make, rule};
use crate::typing::{BaseSort, IsSort, Joined, Type};

/// The type of types.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Sort;

impl<P: Phase> Shaped<P> for Sort {
    const NAME: &'static str = "sort";
    type In<Q: Phase> = Sort;
    fn map<Q: Phase>(self, _: &mut impl Parts<P, Q>) -> Sort {
        self
    }
}

fn type_of_sort(_: Type, _: Sort, _: &mut Context) -> Got<Value> {
    Ok(make(Sort))
}

fn is_sort(_: IsSort, _: Sort, _: &mut Context) -> Got<bool> {
    Ok(true)
}

fn lowest(_: BaseSort, _: Value, _: &mut Context) -> Got<Value> {
    Ok(make(Sort))
}

fn joined(_: Joined, _: (Sort, Sort), _: &mut Context) -> Got<Value> {
    Ok(make(Sort))
}

fn write_universe(_: Elaborate, _: Universe, _: &mut Context) -> Got<Elaborated> {
    Ok(Elaborated { term: make(Sort), type_: make(Sort) })
}

/// The universe in the kernel.
pub fn kernel() -> Feature {
    Feature { rules: vec![rule(type_of_sort), rule(is_sort), rule(lowest), rule(joined)], ..Feature::default() }
}

/// The universe in the elaborator.
pub fn elaborator() -> Feature {
    Feature { rules: vec![rule(write_universe), rule(is_sort), rule(lowest), rule(joined)], ..Feature::default() }
}

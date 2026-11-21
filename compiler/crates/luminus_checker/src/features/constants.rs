//! Constants and keys (`language/values.md`, Constants and keys): what is
//! chosen at compile time belongs to a definition, and what the checker
//! computes is closed and comes to a value form. Each rule stands with
//! the construct it is written on; this feature answers what the
//! checker computes.
//!
//! **Where a key stands** (`functions.rs`). A key is a binder written
//! `constant T` of a function type, and of a function where its type has
//! one (`KeyOutOfPlace` otherwise, and on a binder of a tuple type).
//! Chosen at compile time are a key, and a binder of a function that runs
//! whose type is a sort or a family of types, a function type whose
//! result is a sort (`compile_time::chosen_type`). They, and a result
//! `constant U`, which makes a function the checker runs, stand only on
//! the function that is the whole value of a definition: a definition is
//! compiled once per value of them, and a lambda is not. The type of a key
//! names no binder before it that runs: a binder that is no key, is not
//! chosen at compile time and whose type, under its mark, is of no class
//! `ghost`. Naming is read off the term as written
//! (`computation::parameters_named`).
//!
//! **What the checker computes** (`Computed`, asked by the rules of a
//! `constant` binding and of a call): a `constant` binding, the argument
//! of a key at a call that is compiled (of a function that runs or of a
//! constructor, standing where code runs), and a call of a function the
//! checker runs, with its arguments in the program. Such a part is
//! closed: asked where code runs, what it uses mentions no variable of
//! the program bound outside it (`NotClosed`). A variable of the program
//! is one the context does not say is a constant (`Bound`: a key, a
//! binder chosen at compile time or of a function the checker runs, a
//! constant), that is bound to no closed value, that is no piece of a
//! closed one by what a branch learned, and that its binder does not hold
//! `ghost` (`World::closed_variable`). This is the modal context of Davies
//! and Pfenning ("A modal analysis of staged computation", JACM 2001): the
//! term of `box M` is typed with the ordinary context emptied. Then its
//! value is read to a normal form, part by part (`compile_time::value_form`):
//! a constructor with its fields in the program, a tuple, a number, a
//! function, a type, the name of a definition, a static address and an
//! address at an offset of value forms, read where every definition of the
//! block unfolds, as a copy is computed.
//!
//! **Where paths meet** (`sequences.rs`, and the call of a join point in
//! `functions.rs`). The head of a loop, a join point that calls itself by
//! an order or `unbounded`, has no key: a turn reads it before the turns
//! that write it are read. A join point where the branches of a `match`
//! meet may have one, a key of the definition around it, and the argument
//! of it at a call inside a branch on a subject the checker does not
//! compute is a constant written on a path it does not decide
//! (`UndecidedPath`): a `match` the checker computes takes its branch in
//! each copy (`compile_time::decided`). A branch knows how many variables
//! were bound where the innermost such branch around it starts
//! (`World::branching`), so a call compares that with the join point's
//! name.
//!
//! Time: for a part the checker computes, the question of it where code
//! runs, one class question for each variable of the program it uses, and
//! the steps of its normal form, one for each node.

use luminus_rules::{Array, Feature, Question, Refusal, ValueId, ask, indices, rule};
use luminus_structures::Handle;

use crate::World;
use crate::compile_time::value_form;
use crate::features::answers::{Hold, hold_of};
use crate::features::{self, Here};
use crate::waiting::{Budget, Work};
use crate::world::{Asked, Standing, Wrong};

pub struct Constants;
impl Feature for Constants {}

/// That the checker computes the part a question asks of.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Computed(Handle<Asked>);

impl luminus_rules::Value for Computed {
    fn id(self) -> ValueId {
        ValueId(u64::from(self.0.word()))
    }
    fn of(id: ValueId) -> Computed {
        Computed(Handle::from_word(id.0 as u32).expect("a question"))
    }
}

impl Question for Computed {
    type Answer = ();
    type Owner = Constants;
    fn join(self, (): (), (): ()) -> Option<()> {
        Some(())
    }
}

impl World<'_> {
    /// The question that the checker computes the part `asked` asks of.
    pub(crate) fn computed(&self, asked: Asked) -> Computed {
        Computed(self.asked.intern(asked))
    }
}

/// What the checker computes, the part the question asks of: closed, and
/// its value a value form, or stopped only at constants of the definition.
#[rule]
pub(crate) fn computed<'b>(question: Computed, world: &World<'b>) -> Result<(), Refusal> {
    let asked = world.asked(question.0);
    let asked = Asked {
        standing: Standing::Runs,
        ..asked
    };
    let here = Here::new(world, asked);
    let typed = match asked.expected {
        Some(_) => ask(world.check(asked)).await?,
        None => ask(world.infer(asked)).await?,
    };
    let depth = world.depth(asked.context);
    let mut budget = Budget::new();
    let variables = Array::of(world.answer(typed).uses.variables(world), world);
    for at in indices(0..variables.len()) {
        let (level, site) = variables.read(world)[at];
        if level >= depth {
            continue;
        }
        let context = asked.context;
        let step = move |work: &mut Work<'_>| world.closed_variable(work, context, level);
        let closed;
        (budget, closed) = features::computed(asked, budget, step, world).await?;
        if closed {
            continue;
        }
        let Some(node) = world.variable_node(asked.context, level).copied() else {
            return Err(here.refuse(Wrong::Malformed));
        };
        let hold = hold_of(
            asked,
            (node.type_, asked.context, node.mark, Standing::Runs),
            world,
        )
        .await?;
        if hold != Hold::Ghost {
            return Err(world.fault(
                Asked {
                    term: site,
                    ..asked
                },
                Wrong::NotClosed,
            ));
        }
    }
    let type_ = world.answer(typed).type_;
    let step = move |work: &mut Work<'_>| {
        let value = here.evaluate(work, asked.context, asked.term)?;
        value_form(here.reader(), work, value, Some(type_))
    };
    features::computed(asked, budget, step, world).await?;
    Ok(())
}

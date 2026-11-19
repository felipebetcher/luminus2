//! What every rule of a check shares (`scratchpad/kernel-on-machine/design.md`):
//! the block in work, which does not change, and what only grows: the
//! store of values, the contexts, the questions asked and their answers.
//! A rule is given it by `&`, and nothing in it can be changed in a way
//! another rule sees but by adding what an equal addition would give.
//!
//! Time: O(1) expected for each handle made or read.

use luminus_rules::{Refusal, ValueId};
use luminus_structures::{Id, Interned};
use luminus_terms::{Block, Member, Read, Term};

use crate::values::{Environment, Source, Store, Value};

/// The block in work, and what the rules share.
pub struct World<'b> {
    pub(crate) block: &'b Block,
    pub(crate) store: Store,
    pub(crate) contexts: Interned<ContextNode>,
    pub(crate) asked: Interned<Asked>,
    pub(crate) typed: Interned<TypedNode>,
    pub(crate) faults: Interned<Fault>,
}

impl<'b> World<'b> {
    pub fn new(block: &'b Block) -> World<'b> {
        World {
            block,
            store: Store::new(),
            contexts: Interned::new(),
            asked: Interned::new(),
            typed: Interned::new(),
            faults: Interned::new(),
        }
    }

    /// The block a source names.
    pub(crate) fn source(&self, source: Source) -> &Block {
        match source {
            Source::Work => self.block,
            Source::Imported(held) => self.store.held(held),
        }
    }

    pub(crate) fn context(&self, context: Context) -> Option<&ContextNode> {
        context.0.map(|id| self.contexts.get(id))
    }

    /// The context with one more variable, of `type_`, whose value is
    /// `value` where a binding gives one and the variable itself
    /// otherwise.
    pub(crate) fn bind(&self, context: Context, type_: Value, value: Option<Value>) -> Context {
        let depth = self.depth(context);
        let value = value.unwrap_or_else(|| self.store.variable(depth));
        let environment = self.store.push(self.environment(context), value);
        Context(Some(self.contexts.intern(ContextNode {
            type_,
            parent: context,
            environment,
        })))
    }

    pub(crate) fn depth(&self, context: Context) -> u32 {
        self.store.length(self.environment(context))
    }

    pub(crate) fn environment(&self, context: Context) -> Environment {
        self.context(context)
            .map_or(Environment::EMPTY, |node| node.environment)
    }

    /// The type of the variable `index`, counted from the innermost.
    pub(crate) fn type_of(&self, context: Context, index: u32) -> Option<Value> {
        let mut at = context;
        for _ in 0..index {
            at = self.context(at)?.parent;
        }
        self.context(at).map(|node| node.type_)
    }

    pub(crate) fn typed(&self, node: TypedNode) -> Typed {
        Typed(self.typed.intern(node))
    }

    pub(crate) fn answer(&self, typed: Typed) -> TypedNode {
        *self.typed.get(typed.0)
    }

    /// A refusal for a fault of `term`.
    pub(crate) fn fault(&self, at: Asked, wrong: Wrong) -> Refusal {
        Refusal::Data(ValueId(u64::from(
            self.faults
                .intern(Fault {
                    member: at.member,
                    term: Some(at.term),
                    wrong,
                })
                .word(),
        )))
    }

    pub(crate) fn member_fault(&self, member: Member, wrong: Wrong) -> Refusal {
        Refusal::Data(ValueId(u64::from(
            self.faults
                .intern(Fault {
                    member,
                    term: None,
                    wrong,
                })
                .word(),
        )))
    }

    /// The fault a refusal carries.
    pub(crate) fn fault_of(&self, refusal: Refusal) -> Option<Fault> {
        match refusal {
            Refusal::Data(id) => {
                let word = u32::try_from(id.0).ok()?;
                Id::from_word(word).map(|id| *self.faults.get(id))
            }
            Refusal::Reason(_) => None,
        }
    }

    pub(crate) fn tag(&self, term: Term) -> luminus_terms::Tag {
        self.block.tag(term)
    }
}

/// The variables in scope: the type of each, by level, and the
/// environment that gives each its value.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Context(pub(crate) Option<Id<ContextNode>>);

impl Context {
    pub const EMPTY: Context = Context(None);
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ContextNode {
    pub(crate) type_: Value,
    pub(crate) parent: Context,
    pub(crate) environment: Environment,
}

/// Where in the block a term is read: the members it sees declared and
/// the position of the clock (`language/syntax.md`, Termination), which
/// says which definitions of the block unfold.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Clock {
    pub(crate) declared: u32,
    pub(crate) position: u32,
}

/// A question about a term of the block in work.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Asked {
    pub(crate) term: Term,
    pub(crate) context: Context,
    /// The type a term is checked against; none where it is inferred.
    pub(crate) expected: Option<Value>,
    /// The member whose terms it reads, which a fault names.
    pub(crate) member: Member,
    pub(crate) clock: Clock,
}

/// What a term was found to be.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Typed(pub(crate) Id<TypedNode>);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct TypedNode {
    pub(crate) type_: Value,
}

impl luminus_rules::Value for Typed {
    fn id(self) -> ValueId {
        ValueId(u64::from(self.0.word()))
    }
    fn of(id: ValueId) -> Typed {
        Typed(Id::from_word(id.0 as u32).expect("a handle of a typed term"))
    }
}

/// Why a block is refused.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Wrong {
    /// A term no typed term reduces to: a variable with no binder, a call
    /// of what is no function.
    Malformed,
    /// A mention of a member not declared where it is read.
    Undeclared,
    /// A term of one type where another is asked: the type found, where
    /// the term has one, and the type asked.
    Mismatch {
        found: Option<Value>,
        expected: Value,
    },
    /// What stands where a type is asked is no type.
    NotAType,
    /// A form the checker has no rule for yet.
    Unread(luminus_terms::Tag),
    /// A computation went past its budget.
    Bound,
}

/// A fault: the member, the term where one is named, and what is wrong.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Fault {
    pub member: Member,
    pub term: Option<Term>,
    pub wrong: Wrong,
}

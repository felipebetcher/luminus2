//! A value read one level deep, for whoever writes a value back as a term.
//!
//! The kernel never reads a value this way: it compares values and types
//! terms. An elaborator does, to write the solution of an unknown and the
//! type it found for a definition. Each reading is O(1), but a `shape`
//! first computes what is suspended at the head of the value.

use std::sync::Arc;

use luminus_terms::{Block, Class, Default, Member, Site};

use crate::check::Check;
use crate::run::{Refusal, Run, Wrong};
use crate::typing::Telescope;
use crate::value::{
    Arguments, Closure, ClosureNode, Elimination, Environment, Flexible, Global, Head, Instance,
    Local, Neutral, Value,
};

/// A member mentioned at a site of a reading of a block.
#[derive(Clone, Copy, Debug)]
pub struct Mentioned<'s> {
    /// The block of the member; none for the block in work.
    pub block: Option<&'s Arc<Block>>,
    pub member: Member,
    pub at: Instance,
    pub site: Option<Site>,
}

/// A value, one level deep.
#[derive(Clone, Copy, Debug)]
pub enum Shape<'s, U> {
    Sort(Option<Class>),
    /// Read through `Check::open`.
    FunctionType,
    /// Read through `Check::open`.
    Function,
    /// A former, a constructor or a declared member, with its arguments
    /// once it is called.
    Rigid(Mentioned<'s>, Option<Arguments>),
    Local(Local<U>),
    /// An unknown with no solution, in the environment it is read in.
    Unknown {
        unknown: U,
        environment: Environment,
    },
    Neutral(Neutral<U>),
}

/// A shape and the value it is of, forced.
pub type Shaped<'s, U> = (Shape<'s, U>, Value<U>);

/// What stands at the head of a neutral.
#[derive(Clone, Copy, Debug)]
pub enum HeadShape<'s, U> {
    Local(Local<U>),
    Unknown {
        unknown: U,
        environment: Environment,
    },
    Definition(Mentioned<'s>),
}

/// A neutral, one elimination deep.
#[derive(Clone, Copy, Debug)]
pub struct NeutralShape<'s, U> {
    pub head: HeadShape<'s, U>,
    /// The neutral this one eliminates; none where it eliminates its head
    /// itself, or is its head alone.
    pub of: Option<Neutral<U>>,
    pub elimination: Option<EliminationShape>,
}

#[derive(Clone, Copy, Debug)]
pub enum EliminationShape {
    Apply(Arguments),
    /// The `match` whose scrutinee is the neutral, read through
    /// `branch_count`, `motive_at` and `branch_at`.
    Match(Closure),
}

/// What a binder says beside its type.
#[derive(Clone, Debug)]
pub struct BinderShape<U> {
    pub name: Option<String>,
    pub mark: Option<Class>,
    pub default: DefaultShape<U>,
}

/// What a call that leaves a binder out gets for it, a given default as
/// its value under the binders before it.
#[derive(Clone, Copy, Debug)]
pub enum DefaultShape<U> {
    Written,
    Found,
    Given(Value<U>),
}

impl<'s, R: Run<'s>> Check<'s, R> {
    fn mentioned(&self, global: Global, at: Instance, site: Option<Site>) -> Mentioned<'s> {
        Mentioned {
            block: self.state.block_of(global),
            member: global.member,
            at,
            site,
        }
    }

    fn flexible_shape(&self, flexible: Flexible<R::Unknown>) -> (R::Unknown, Environment) {
        let node = self.state.region.flexibles[flexible.0];
        (node.unknown, node.environment)
    }

    /// The value with what is suspended computed and a solved unknown at
    /// its head replaced. No definition is opened.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn force(&mut self, value: Value<R::Unknown>) -> Result<Value<R::Unknown>, Wrong> {
        self.state.force(&self.run, value)
    }

    /// A value one level deep, and the value forced, which is the one the
    /// shape is of.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn shape(&mut self, value: Value<R::Unknown>) -> Result<Shaped<'s, R::Unknown>, Wrong> {
        let value = self.force(value)?;
        let shape = match value {
            Value::Sort(class) => Shape::Sort(class),
            Value::FunctionType(_) => Shape::FunctionType,
            Value::Function(_) => Shape::Function,
            Value::Rigid(rigid) => {
                let node = self.state.region.rigids[rigid.0];
                Shape::Rigid(
                    self.mentioned(node.global, node.at, node.site),
                    node.arguments,
                )
            }
            Value::Local(local) => Shape::Local(local),
            Value::Unknown(flexible) => {
                let (unknown, environment) = self.flexible_shape(flexible);
                Shape::Unknown {
                    unknown,
                    environment,
                }
            }
            Value::Neutral(neutral) => Shape::Neutral(neutral),
            Value::Suspended(_) => return Err(Wrong::Malformed),
        };
        Ok((shape, value))
    }

    #[must_use]
    pub fn neutral(&self, neutral: Neutral<R::Unknown>) -> NeutralShape<'s, R::Unknown> {
        let node = self.state.region.neutrals[neutral.0];
        NeutralShape {
            head: match node.head {
                Head::Local(local) => HeadShape::Local(local),
                Head::Unknown(flexible) => {
                    let (unknown, environment) = self.flexible_shape(flexible);
                    HeadShape::Unknown {
                        unknown,
                        environment,
                    }
                }
                Head::Definition { global, at, site } => {
                    HeadShape::Definition(self.mentioned(global, at, site))
                }
            },
            of: node.of,
            elimination: node.elimination.map(|elimination| match elimination {
                Elimination::Apply(arguments) => EliminationShape::Apply(arguments),
                Elimination::Match(closure) => EliminationShape::Match(closure),
            }),
        }
    }

    /// A neutral with its head opened one step; none where it does not
    /// open.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn unfold(
        &mut self,
        neutral: Neutral<R::Unknown>,
    ) -> Result<Option<Value<R::Unknown>>, Wrong> {
        self.state.unfolded(&self.run, neutral)
    }

    /// One value of a run of arguments.
    ///
    /// # Errors
    ///
    /// `Malformed` where the run has no such value.
    pub fn argument_at(
        &self,
        arguments: Arguments,
        position: usize,
    ) -> Result<Value<R::Unknown>, Wrong> {
        if position >= arguments.count() {
            return Err(Wrong::Malformed);
        }
        self.state
            .region
            .value(arguments.start + position as u32)
            .ok_or(Wrong::Malformed)
    }

    /// The mention the reading of a block stands under; none for the
    /// block in work.
    #[must_use]
    pub fn under_mention(&self, instance: Instance) -> Option<(Instance, Option<Site>)> {
        self.state.under(instance)
    }

    /// The type of a variable of the check.
    #[must_use]
    pub fn local_type(&self, local: Local<R::Unknown>) -> Value<R::Unknown> {
        self.state.region.locals[local.0].type_
    }

    /// A new variable of a type.
    pub fn variable(&mut self, type_: Value<R::Unknown>) -> Value<R::Unknown> {
        self.state.region.local(type_)
    }

    /// The value of a term of the block in work that stands as an
    /// argument: a call or a `match` is computed when first asked.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a term no typed term reduces to.
    pub fn argument(
        &mut self,
        term: luminus_terms::Term,
        environment: Environment,
    ) -> Result<Value<R::Unknown>, Wrong> {
        let root = self.state.root;
        self.state.argument(&self.run, root, term, environment)
    }

    /// The binders of a function type or of a function, with none given.
    /// For a function, `result` is its body.
    ///
    /// # Errors
    ///
    /// `NotAFunction` where the value is neither, and the unknown it waits
    /// on.
    pub fn open(&mut self, value: Value<R::Unknown>) -> Result<Telescope, Refusal<R::Unknown>> {
        match self.force(value)? {
            Value::FunctionType(closure) | Value::Function(closure) => {
                Ok(self.telescope_of(closure)?)
            }
            other => Err(self.refuse(other, Wrong::NotAFunction)),
        }
    }

    /// What the next binder of a telescope says beside its type: its name,
    /// its mark, and its default under the values given so far.
    ///
    /// # Errors
    ///
    /// `ArgumentCount` where every binder has a value.
    pub fn binder_shape(
        &mut self,
        telescope: &Telescope,
    ) -> Result<BinderShape<R::Unknown>, Wrong> {
        let binder = self.next_binder(telescope)?;
        let closure = self.closure_of(telescope);
        let name = binder
            .name
            .map(|name| self.state.text(&self.run, closure, name).to_owned());
        let default = match binder.default {
            Default::Written => DefaultShape::Written,
            Default::Found => DefaultShape::Found,
            Default::Given(term) => DefaultShape::Given(self.state.argument(
                &self.run,
                closure.instance,
                term,
                Self::inside(telescope),
            )?),
        };
        Ok(BinderShape {
            name,
            mark: binder.mark,
            default,
        })
    }

    /// The names of the binders of a function type, in order.
    ///
    /// # Errors
    ///
    /// `NotAFunction` where the type is no function type, and the unknown
    /// it waits on.
    pub fn binder_names(
        &mut self,
        function_type: Value<R::Unknown>,
    ) -> Result<Vec<Option<String>>, Refusal<R::Unknown>> {
        let telescope = self.telescope(function_type)?;
        Ok(self.telescope_names(&telescope)?)
    }

    /// The names of the binders of a telescope, given or not, in order.
    ///
    /// # Errors
    ///
    /// `Malformed` for a telescope of no function type.
    pub fn telescope_names(&self, telescope: &Telescope) -> Result<Vec<Option<String>>, Wrong> {
        let closure = self.closure_of(telescope);
        (0..telescope.count() as usize)
            .map(|position| {
                let binder = self.state.binder(&self.run, closure, position)?;
                Ok(binder
                    .name
                    .map(|name| self.state.text(&self.run, closure, name).to_owned()))
            })
            .collect()
    }

    fn match_of(&self, closure: Closure) -> ClosureNode {
        self.state.region.closures[closure.0]
    }

    /// How many branches the `match` of an elimination has.
    ///
    /// # Errors
    ///
    /// `Malformed` where the closure is of no `match`.
    pub fn branch_count(&self, closure: Closure) -> Result<usize, Wrong> {
        self.state.match_parts(&self.run, self.match_of(closure))
    }

    /// The motive of the `match` of an elimination at a value.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a term no typed term reduces to.
    pub fn motive_at(
        &mut self,
        closure: Closure,
        value: Value<R::Unknown>,
    ) -> Result<Value<R::Unknown>, Wrong> {
        let node = self.match_of(closure);
        self.state.enter_branch(&self.run, node, None, &[value])
    }

    /// How many fields a branch of the `match` of an elimination binds;
    /// none for a constructor that has no branch.
    ///
    /// # Errors
    ///
    /// `Malformed` where the closure is of no `match`.
    pub fn branch_fields(&self, closure: Closure, number: usize) -> Result<Option<usize>, Wrong> {
        self.state
            .branch_fields(&self.run, self.match_of(closure), number)
    }

    /// A branch of the `match` of an elimination at values for its fields.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a term no typed term reduces to.
    pub fn branch_at(
        &mut self,
        closure: Closure,
        number: usize,
        fields: &[Value<R::Unknown>],
    ) -> Result<Value<R::Unknown>, Wrong> {
        let node = self.match_of(closure);
        self.state
            .enter_branch(&self.run, node, Some(number), fields)
    }
}

impl<'s, R: Run<'s>> Check<'s, R> {
    fn closure_of(&self, telescope: &Telescope) -> ClosureNode {
        self.state.region.closures[telescope.closure().0]
    }

    /// Whether a reading is that of the block in work.
    #[must_use]
    pub fn is_root(&self, instance: Instance) -> bool {
        instance == self.state.root
    }
}

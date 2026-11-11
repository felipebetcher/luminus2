//! The admission of a finished block.
//!
//! The kernel is shown a frozen block and answers whether it stands. It
//! checks the declared type of each member in their order, each reading
//! only the members before it, then each body against its type. A block
//! it admits comes back as an `Admitted`, which nothing else makes: what
//! reads only checked definitions takes an `Admitted`.
//!
//! Time: the typing of the terms of the block, and O(1) for each import to
//! see that its block was admitted. Nothing costs in how many blocks were
//! admitted before. Space: the region of the check, which the next
//! admission uses again, and one entry for each block admitted.
//!
//! Classes, the count of uses, levels, indices, positivity and termination
//! are not checked yet.

use std::collections::HashMap;
use std::sync::Arc;

use luminus_structures::WordBuildHasher;
use luminus_terms::{Block, Declaration, Import, Member, Never, Read, Term};

use crate::check::Check;
use crate::run::{Conversion, Limits, Refusal, Run, Wrong};
use crate::value::{Environment, Global, Region, Value};

impl<'s, R: Run<'s>> Check<'s, R> {
    /// Checks the declared type of a member of the block in work: it is a
    /// type; that of a former ends in a sort; that of a constructor ends
    /// in its former at the constructor's own leading binders, whose types
    /// are those of the former's.
    ///
    /// # Errors
    ///
    /// What the rules refuse, and the unknown a rule waits on.
    pub fn declare(&mut self, member: Member) -> Result<(), Refusal<R::Unknown>> {
        let declaration = self
            .run
            .root()
            .declaration(member)
            .ok_or(Wrong::Undeclared)?;
        self.infer_sort(declaration.type_(), Environment::EMPTY)?;
        match declaration {
            Declaration::Former { type_ } => self.former(type_),
            Declaration::Constructor { type_, former, .. } => self.constructor(type_, former),
            Declaration::Definition { .. } | Declaration::External { .. } => Ok(()),
        }
    }

    /// Checks the body of a member of the block in work against its
    /// declared type, where it has a body.
    ///
    /// # Errors
    ///
    /// What the rules refuse, and the unknown a rule waits on.
    pub fn define(&mut self, member: Member) -> Result<(), Refusal<R::Unknown>> {
        let declaration = self
            .run
            .root()
            .declaration(member)
            .ok_or(Wrong::Undeclared)?;
        let Declaration::Definition { type_, body } = declaration else {
            return Ok(());
        };
        let expected = self.evaluate(type_, Environment::EMPTY)?;
        self.check(body, Environment::EMPTY, expected)
    }

    fn former(&mut self, type_: Term) -> Result<(), Refusal<R::Unknown>> {
        let type_ = self.evaluate(type_, Environment::EMPTY)?;
        let result = match self.weak_head(type_)? {
            Value::FunctionType(_) => {
                let mut telescope = self.telescope(type_)?;
                while telescope.given() < telescope.count() {
                    self.bind(&mut telescope)?;
                }
                self.result(&telescope)?
            }
            other => other,
        };
        match self.weak_head(result)? {
            Value::Sort(_) => Ok(()),
            other => Err(self.refuse(other, Wrong::FormerType)),
        }
    }

    fn constructor(&mut self, type_: Term, former: Member) -> Result<(), Refusal<R::Unknown>> {
        let root = self.state.root;
        let former = self
            .state
            .resolve(&self.run, root, luminus_terms::Target::Own(former));
        let former_type = self.state.declared_type(&self.run, former, root, None)?;
        let type_ = self.evaluate(type_, Environment::EMPTY)?;
        let mut parameters = Vec::new();
        let result = match self.weak_head(type_)? {
            Value::FunctionType(_) => {
                let mut own = self.telescope(type_)?;
                if let Value::FunctionType(_) = self.weak_head(former_type)? {
                    let mut of_former = self.telescope(former_type)?;
                    if own.count() < of_former.count() {
                        return Err(Wrong::ConstructorResult.into());
                    }
                    for _ in 0..of_former.count() {
                        let expected = self.parameter(&of_former)?;
                        let found = self.parameter(&own)?;
                        self.fits(found, expected)?;
                        let variable = self.bind(&mut own)?;
                        self.give(&mut of_former, variable)?;
                        parameters.push(variable);
                    }
                }
                while own.given() < own.count() {
                    self.bind(&mut own)?;
                }
                self.result(&own)?
            }
            other => other,
        };
        if self.is_former_at(result, former, &parameters)? {
            Ok(())
        } else {
            Err(Wrong::ConstructorResult.into())
        }
    }

    /// Whether a type is a former at exactly these variables.
    fn is_former_at(
        &mut self,
        type_: Value<R::Unknown>,
        former: Global,
        parameters: &[Value<R::Unknown>],
    ) -> Result<bool, Wrong> {
        let Value::Rigid(rigid) = self.weak_head(type_)? else {
            return Ok(false);
        };
        let rigid = self.state.region.rigids[rigid.0];
        let (start, count) = rigid
            .arguments
            .map_or((0, 0), |given| (given.start, given.count as usize));
        if !self.state.same_global(rigid.global, former) || count != parameters.len() {
            return Ok(false);
        }
        for (position, parameter) in parameters.iter().enumerate() {
            let argument = self.state.region.value(start + position as u32);
            let argument = argument.ok_or(Wrong::Malformed)?;
            if self.state.force(&self.run, argument)? != *parameter {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// The kernel's run of the rules: over a frozen block, with no unknown.
struct Admission<'s> {
    block: &'s Block,
    /// How many members have their declared type checked. A mention reads
    /// only those.
    declared: usize,
}

impl<'s> Run<'s> for Admission<'s> {
    type Unknown = Never;
    type Root = Block;

    fn root(&self) -> &Block {
        self.block
    }

    fn imported(&self, import: Import) -> (&'s Block, Member) {
        self.block.imported(import)
    }

    fn declared(&self, member: Member) -> Option<Declaration> {
        if member.index() < self.declared {
            self.block.declaration(member)
        } else {
            None
        }
    }

    fn solution(&self, unknown: Never) -> Option<Value<Never>> {
        match unknown {}
    }

    fn type_of(&self, unknown: Never) -> Value<Never> {
        match unknown {}
    }

    fn flexible(
        _check: &mut Check<'s, Self>,
        unknown: Never,
        _flexible: Value<Never>,
        _other: Value<Never>,
    ) -> Result<Conversion<Never>, Wrong> {
        match unknown {}
    }
}

/// A block the kernel admitted. Only `Kernel::admit` makes one.
#[derive(Clone, Debug)]
pub struct Admitted {
    block: Arc<Block>,
}

impl Admitted {
    #[must_use]
    pub fn block(&self) -> &Arc<Block> {
        &self.block
    }
}

/// Why the kernel does not admit a block.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Refused {
    /// The member that does not stand; none where the block itself does
    /// not.
    pub member: Option<Member>,
    pub reason: Wrong,
}

pub struct Kernel {
    /// The blocks admitted, by their address, which each entry keeps
    /// alive and so its own.
    admitted: HashMap<usize, Arc<Block>, WordBuildHasher>,
    region: Region<Never>,
    limits: Limits,
}

impl Kernel {
    #[must_use]
    pub fn new(limits: Limits) -> Self {
        Self {
            admitted: HashMap::default(),
            region: Region::new(),
            limits,
        }
    }

    /// Checks a block and admits it.
    ///
    /// # Errors
    ///
    /// The first member that does not stand, with the reason.
    pub fn admit(&mut self, block: Arc<Block>) -> Result<Admitted, Refused> {
        let address = |block: &Arc<Block>| Arc::as_ptr(block) as usize;
        if block
            .imports()
            .any(|import| !self.admitted.contains_key(&address(import)))
        {
            return Err(Refused {
                member: None,
                reason: Wrong::NotAdmitted,
            });
        }
        let run = Admission {
            block: &block,
            declared: 0,
        };
        let mut check = Check::new(run, std::mem::take(&mut self.region), self.limits);
        let result = Self::check_members(&mut check, &block);
        self.region = check.finish().1;
        result?;
        self.admitted.insert(address(&block), Arc::clone(&block));
        Ok(Admitted { block })
    }

    fn check_members<'s>(
        check: &mut Check<'s, Admission<'s>>,
        block: &Block,
    ) -> Result<(), Refused> {
        let refused = |member| {
            move |refusal| {
                let Refusal::Wrong(reason) = refusal;
                Refused {
                    member: Some(member),
                    reason,
                }
            }
        };
        for member in block.members() {
            check.declare(member).map_err(refused(member))?;
            check.run_mut().declared += 1;
        }
        for member in block.members() {
            check.define(member).map_err(refused(member))?;
        }
        Ok(())
    }
}

impl Default for Kernel {
    fn default() -> Self {
        Self::new(Limits::default())
    }
}

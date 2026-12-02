//! What a proposition holds, and what may be read out of a proof
//! (`language/theory.md`, rule 4 of Rules).
//!
//! Two proofs of one proposition convert (`convert.rs`), so which proof
//! a value is must never decide data. Three checks keep it so:
//!
//! - a field of a constructor of a `proposition type` is a proposition, a
//!   value the indices of the result fix, or a value of an objective type
//!   (`language/proofs.md`, `Objective`), a parameter `T` where another
//!   parameter is `Objective(T)`;
//! - a `match` on a proof whose type is no proposition is allowed only
//!   where the proposition has at most one constructor, whose fields are
//!   propositions or fixed by the indices, none naming the proposition:
//!   the criterion of Gilbert, Cockx, Sozeau and Tabareau, "Definitional
//!   proof-irrelevance without K", POPL 2019, section 2.4, less a
//!   recursive field, which is what makes `Acc` loop there (section
//!   2.3);
//! - a field of a proof is read only where its type is a proposition.
//!
//! A `match` on a class of a quotient whose type is no proposition owes
//! a proof that related values give one value (`matching.rs`,
//! `respects`); a statement that takes a class apart has no branch to
//! show it of, and is refused there.
//!
//! Time: O(the fields of the constructors) for each check.

use luminus_conversion::for_rules::ConvertingForRules;
use luminus_conversion::judgment::{Fact, JudgedFacts, Judgment, Premises};
use luminus_conversion::layer::Aside;
use luminus_terms::{Declaration, Member, Read, Target};
use luminus_work::for_rules::WorkForRules;

use crate::layer::Typing;
use crate::value::{Arguments, Global, RigidNode, Value};
use luminus_conversion::mentions::{Mentions, Met, Walk};
use luminus_work::run::FaultKind;
use luminus_work::run::Rule;
use luminus_work::run::Wrong;

/// What a `match` owes where its motive is no proposition, of a value
/// whose type makes it ask (`Check::motive_matters`).
#[derive(Clone, Copy)]
pub enum Owed {
    /// A class of a quotient: the proof that related values give one
    /// value.
    Proof,
    /// A proof that gives data only to a proposition: the motive must be
    /// one.
    Proposition,
}

/// A binder as a variable, with its type.
type Bound = (Value, Value);

impl<'s> Typing<'s> {
    /// Checks that each field of each constructor of a `proposition
    /// type` of the block in work is one a proposition may hold. A type
    /// that states no `proposition` stands. It is asked once every
    /// constructor of the type is declared.
    ///
    /// # Errors
    ///
    /// `FieldNotObjective`, and what the classes refuse.
    pub(crate) fn proposition_holds(&mut self, former: Member) -> Rule<()> {
        let Some(Declaration::Former { parameters, .. }) = self.work().declaration(former) else {
            return Ok(());
        };
        let root = self.state().root();
        let global =
            self.evaluating(|machine, work| machine.resolve(work, root, Target::Own(former)));
        let declared = self.evaluating(|machine, work| machine.type_by_rule(work, global))?;
        let mut sort = self.weak_head(declared)?;
        if let Value::FunctionType(_) = sort {
            let mut telescope = self.telescope(declared)?;
            self.open_binders(&mut telescope)?;
            let result = self.result(&telescope)?;
            sort = self.weak_head(result)?;
        }
        if !matches!(
            sort,
            Value::Sort(Some(luminus_terms::Class::Proposition), _)
        ) {
            return Ok(());
        }
        for constructor in self.state().constructor_globals(self.work(), global) {
            if !self.fields_of_a_proof(constructor, parameters, None)? {
                return Err(Wrong::Fault(FaultKind::FieldNotObjective).into());
            }
        }
        Ok(())
    }

    /// Whether each field of a constructor is a proposition, fixed by
    /// the indices of the result, or, with no `itself`, of an objective
    /// type. With `itself`, the type the constructor
    /// is of, no field names that type: the fields are those a `match`
    /// into data may bind.
    fn fields_of_a_proof(
        &mut self,
        constructor: Global,
        parameters: u32,
        itself: Option<Global>,
    ) -> Rule<bool> {
        let declared = self.evaluating(|machine, work| machine.type_by_rule(work, constructor))?;
        if !matches!(self.weak_head(declared)?, Value::FunctionType(_)) {
            return Ok(true);
        }
        let mut telescope = self.telescope(declared)?;
        let mut binders = Vec::new();
        binders.extend(
            self.open_binders(&mut telescope)?
                .into_iter()
                .map(|(type_, variable)| (variable, type_)),
        );
        let result = self.result(&telescope)?;
        let indices = match self.weak_head(result)? {
            Value::Rigid(rigid) => self.state().region()[rigid]
                .arguments()
                .unwrap_or(Arguments::NONE),
            Value::Sort(..)
            | Value::Constructed(_)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => Arguments::NONE,
        };
        for &(field, type_) in &binders[parameters as usize..] {
            if let Some(itself) = itself {
                let mut met = Vec::new();
                self.mentioned_globals(type_, &mut met)?;
                if met
                    .iter()
                    .any(|global| self.state().same_global(*global, itself))
                {
                    return Ok(false);
                }
            }
            if self.is_proposition(type_)? || self.fixed_by(field, indices, parameters)? {
                continue;
            }
            if itself.is_none() && self.has_objective(type_, &binders[..parameters as usize])? {
                continue;
            }
            return Ok(false);
        }
        Ok(true)
    }

    /// Whether a field stands in an index of the result as a variable or
    /// under constructors only: the index says what the field is.
    fn fixed_by(
        &mut self,
        field: Value,
        result: Arguments,
        parameters: u32,
    ) -> Result<bool, Wrong> {
        let Value::Local(field) = field else {
            return Ok(false);
        };
        for position in parameters..result.count() {
            let Some(index) = self.state().region().argument(result, position) else {
                continue;
            };
            let mut sought = |met: Met| matches!(met, Met::Local(local) if local == field);
            let mut walk = Walk::new(&mut sought);
            if self.mentions(&mut walk, index, true)? == Mentions::UnderConstructors {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether a field's type is objective (`language/proofs.md`,
    /// `Objective`): the walk of the judgment, with the types of the
    /// parameters as its facts, so a parameter `T` is objective where
    /// another is `Objective(T)`. A premise that is no judgment fails:
    /// the rules search nothing. O(the walk of the type).
    fn has_objective(&mut self, type_: Value, parameters: &[Bound]) -> Rule<bool> {
        let facts: Vec<Fact> = parameters
            .iter()
            .map(|&(_, type_)| Fact { type_, over: false })
            .collect();
        let mut read = Vec::new();
        Ok(self
            .judge_type(
                Judgment::Objective,
                type_,
                &mut JudgedFacts::Given(&facts),
                Premises::Fail,
                &mut read,
            )?
            .is_none())
    }

    /// What rule 4 asks of a `match`: `former` is the type of the
    /// scrutinee at its arguments, and `motive` the type of the `match`.
    /// The answer is whether the `match` is on a class of a quotient and
    /// owes the proof that related values give one value. The motive is
    /// read only where the answer depends on it (`motive_matters`), so a
    /// driver that finds the motive once the branches are walked waits on
    /// nothing elsewhere.
    ///
    /// # Errors
    ///
    /// `DataOutOfProof`, and what the classes refuse.
    pub(crate) fn match_reads(
        &mut self,
        former: RigidNode,
        scrutinee_type: Value,
        motive: Value,
    ) -> Rule<bool> {
        let Some(owed) = self.motive_matters(former, scrutinee_type)? else {
            return Ok(false);
        };
        if self.is_proposition(motive)? {
            return Ok(false);
        }
        match owed {
            Owed::Proof => Ok(true),
            Owed::Proposition => Err(Wrong::Fault(FaultKind::DataOutOfProof).into()),
        }
    }

    /// Whether what rule 4 asks of a `match` on a value of `former` depends
    /// on its motive, and what is owed where the motive is no
    /// proposition: a class of a quotient owes the proof that related
    /// values give one value, and a proof of a type with several
    /// constructors, or with a field that is no proof, gives data only to
    /// a proposition. A proof of any other type gives what it holds to
    /// any motive. O(the fields of its constructor).
    pub(crate) fn motive_matters(
        &mut self,
        former: RigidNode,
        scrutinee_type: Value,
    ) -> Rule<Option<Owed>> {
        if self.values_of(former.global()).by_constructors().is_none() {
            return Ok(Some(Owed::Proof));
        }
        if !self.is_proposition(scrutinee_type)? {
            return Ok(None);
        }
        let parameters = self.state().parameters(self.work(), former.global())?;
        let constructors = self
            .state()
            .constructor_globals(self.work(), former.global());
        let stands = match constructors[..] {
            [] => true,
            [constructor] => {
                self.fields_of_a_proof(constructor, parameters, Some(former.global()))?
            }
            _ => false,
        };
        Ok((!stands).then_some(Owed::Proposition))
    }
}

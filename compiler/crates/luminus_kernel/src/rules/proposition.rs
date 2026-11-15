//! What a proposition holds, and what may be read out of a proof
//! (`language/theory.md`, rule 4 of Rules).
//!
//! Two proofs of one proposition convert (`convert.rs`), so which proof
//! a value is must never decide data. Three checks keep it so:
//!
//! - a field of a constructor of a `proposition type` is a proposition, a
//!   value the indices of the result fix, or a value of a parameter `T`
//!   whose type has a parameter of type `Objective(T)`;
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

use luminus_terms::{Declaration, Known, Member, Read, Target};

use crate::rules::check::Check;
use crate::rules::count::FaultKind;
use crate::rules::evaluate::Arm;
use crate::rules::mentions::{Mentions, Met, Walk};
use crate::rules::run::Part;
use crate::rules::run::{Refusal, Run, Wrong};
use crate::rules::value::{Arguments, Elimination, Global, Neutral, RigidNode, Value};

/// What a `match` owes where its motive is no proposition, of a value
/// whose type makes it ask (`Check::motive_matters`).
#[derive(Clone, Copy)]
pub(crate) enum Owed {
    /// A class of a quotient: the proof that related values give one
    /// value.
    Proof,
    /// A proof that gives data only to a proposition: the motive must be
    /// one.
    Proposition,
}

type Rule<'s, T, R> = Result<T, Refusal<<R as Run<'s>>::Unknown>>;

/// A binder as a variable, with its type.
type Bound<U> = (Value<U>, Value<U>);

impl<'s, R: Run<'s>> Check<'s, R> {
    /// Checks that each field of each constructor of a `proposition
    /// type` of the block in work is one a proposition may hold. A type
    /// that states no `proposition` stands. It is asked once every
    /// constructor of the type is declared.
    ///
    /// # Errors
    ///
    /// `FieldNotObjective`, and what the classes refuse.
    pub fn proposition_holds(&mut self, former: Member) -> Rule<'s, (), R> {
        let Some(Declaration::Former { parameters, .. }) = self.run.root().declaration(former)
        else {
            return Ok(());
        };
        let root = self.state.root;
        let global = self.state.resolve(&self.run, root, Target::Own(former));
        let declared = self.state.type_by_rule(&self.run, global)?;
        let mut sort = self.weak_head(declared)?;
        if let Value::FunctionType(_) = sort {
            let mut telescope = self.telescope(declared)?;
            while telescope.given() < telescope.count() {
                self.bind(&mut telescope)?;
            }
            let result = self.result(&telescope)?;
            sort = self.weak_head(result)?;
        }
        if !matches!(
            sort,
            Value::Sort(Some(luminus_terms::Class::Proposition), _)
        ) {
            return Ok(());
        }
        for constructor in self.state.constructor_globals(&self.run, global) {
            if !self.fields_of_a_proof(constructor, parameters, None)? {
                return Err(Wrong::Fault(FaultKind::FieldNotObjective).into());
            }
        }
        Ok(())
    }

    /// Whether each field of a constructor is a proposition, fixed by
    /// the indices of the result, or, with no `itself`, of a parameter
    /// that has its `Objective`. With `itself`, the type the constructor
    /// is of, no field names that type: the fields are those a `match`
    /// into data may bind.
    fn fields_of_a_proof(
        &mut self,
        constructor: Global,
        parameters: u32,
        itself: Option<Global>,
    ) -> Rule<'s, bool, R> {
        let declared = self.state.type_by_rule(&self.run, constructor)?;
        if !matches!(self.weak_head(declared)?, Value::FunctionType(_)) {
            return Ok(true);
        }
        let mut telescope = self.telescope(declared)?;
        let mut binders = Vec::new();
        while telescope.given() < telescope.count() {
            let type_ = self.parameter(&telescope)?;
            binders.push((self.bind(&mut telescope)?, type_));
        }
        let result = self.result(&telescope)?;
        let indices = match self.weak_head(result)? {
            Value::Rigid(rigid) => self.state.region.rigids[rigid.0]
                .arguments
                .unwrap_or(Arguments::NONE),
            _ => Arguments::NONE,
        };
        for &(field, type_) in &binders[parameters as usize..] {
            if let Some(itself) = itself {
                let mut met = Vec::new();
                self.mentioned_globals(type_, &mut met)?;
                if met
                    .iter()
                    .any(|global| self.state.same_global(*global, itself))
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
        field: Value<R::Unknown>,
        result: Arguments,
        parameters: u32,
    ) -> Result<bool, Wrong> {
        let Value::Local(field) = field else {
            return Ok(false);
        };
        for position in parameters..result.count {
            let Some(index) = self.state.region.value(result.start + position) else {
                continue;
            };
            let mut sought =
                |met: Met<R::Unknown>| matches!(met, Met::Local(local) if local == field);
            let mut walk = Walk::new(&mut sought);
            if self.mentions(&mut walk, index, true)? == Mentions::UnderConstructors {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether a type is a parameter of which another parameter is the
    /// `Objective`.
    fn has_objective(
        &mut self,
        type_: Value<R::Unknown>,
        parameters: &[Bound<R::Unknown>],
    ) -> Result<bool, Wrong> {
        let type_ = self.weak_head(type_)?;
        if !parameters.iter().any(|(parameter, _)| *parameter == type_) {
            return Ok(false);
        }
        for &(_, of) in parameters {
            let Value::Rigid(rigid) = self.weak_head(of)? else {
                continue;
            };
            let node = self.state.region.rigids[rigid.0];
            let (global, arguments) = (node.global(), node.arguments);
            let (true, Some(given)) = (
                self.is_known(global, |known| {
                    known == Known::Judged(crate::rules::judgment::Judgment::Objective)
                }),
                arguments,
            ) else {
                continue;
            };
            let Some(about) = self.state.region.value(given.start) else {
                continue;
            };
            if self.weak_head(about)? == type_ {
                return Ok(true);
            }
        }
        Ok(false)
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
        scrutinee_type: Value<R::Unknown>,
        motive: Value<R::Unknown>,
    ) -> Rule<'s, bool, R> {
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
        scrutinee_type: Value<R::Unknown>,
    ) -> Rule<'s, Option<Owed>, R> {
        if self.is_known(former.global(), |known| {
            matches!(known, Known::Quotient { .. })
        }) {
            return Ok(Some(Owed::Proof));
        }
        if !self.is_proposition(scrutinee_type)? {
            return Ok(None);
        }
        let parameters = self.state.parameters(&self.run, former.global())?;
        let constructors = self.state.constructor_globals(&self.run, former.global());
        let stands = match constructors[..] {
            [] => true,
            [constructor] => {
                self.fields_of_a_proof(constructor, parameters, Some(former.global()))?
            }
            _ => false,
        };
        Ok((!stands).then_some(Owed::Proposition))
    }

    /// A `match` that waits on a value of a type of one constructor,
    /// where the value is a proof or the constructor has no field: it is
    /// that constructor's branch once the indices of the type of the
    /// value convert with those the constructor fixes, whatever the
    /// value is (`language/theory.md`, Indexed types). With `p:
    /// Equal(a, a)`, `match p { .Reflexivity { v } }` is `v`. A field the
    /// branch binds is that field of the proof, which nothing reads.
    /// Comparing the indices solves no unknown.
    ///
    /// This is the reduction Rocq calls case inversion
    /// (`kernel/cClosure.ml`, `case_inversion`) and Lean K-like
    /// reduction (`src/kernel/inductive.cpp`, `to_cnstr_when_K`). None
    /// where no `match` of the neutral is such, or the indices do not
    /// convert. O(1) for a neutral that holds no `match`; else the type
    /// of the value, which is kept, and one comparison of two types.
    pub(crate) fn match_step(
        &mut self,
        neutral: Neutral<R::Unknown>,
    ) -> Result<Option<Value<R::Unknown>>, Wrong> {
        if self.state.region.neutrals[neutral.0].plain {
            return Ok(None);
        }
        // The `match` nearest the head: those around it wait on it.
        let mut innermost = None;
        let mut at = Some(neutral);
        while let Some(here) = at {
            let node = self.state.region.neutrals[here.0];
            if let Some(Elimination::Match(closure)) = node.elimination {
                innermost = Some((here, closure, node));
            }
            at = node.of;
        }
        let Some((waiting, closure, node)) = innermost else {
            return Ok(None);
        };
        let Some(scrutinee) = node.eliminated() else {
            return Ok(None);
        };
        let Some(type_) = self.type_of_waiting(scrutinee)? else {
            return Ok(None);
        };
        let Value::Rigid(former) = self.weak_head(type_)? else {
            return Ok(None);
        };
        let former = self.state.region.rigids[former.0];
        if !matches!(
            self.state
                .declaration(&self.run, former.global(), Part::Kind),
            Some(Declaration::Former { .. })
        ) {
            return Ok(None);
        }
        let [constructor] = self.state.constructor_mentions(&self.run, former.mention)[..] else {
            return Ok(None);
        };
        let proof = self.is_proposition(type_)?;
        let (telescope, declared) = self.fields_of(former, constructor)?;
        let mut fields = Vec::new();
        let gives = match telescope {
            Some(mut telescope) => {
                while telescope.given() < telescope.count() {
                    if !proof {
                        return Ok(None);
                    }
                    let field = self
                        .state
                        .project(&self.run, scrutinee, fields.len() as u32)?;
                    self.give(&mut telescope, field)?;
                    fields.push(field);
                }
                self.result(&telescope)?
            }
            None => declared,
        };
        if !self.converts_as_it_stands(gives, type_)? {
            return Ok(None);
        }
        let closure = self.state.region.closures[closure.0];
        let branch = self
            .state
            .enter_branch(&self.run, closure, Arm::Constructor(0), &fields)?;
        self.state.region.unfold_compared(waiting, branch);
        self.state.unfolded(&self.run, neutral)
    }
}

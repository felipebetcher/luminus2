//! A proof a proposer found, written as the solution of a hole: the steps
//! of an explanation of decided equality (`language/proofs.md`, Decided
//! equality), each a statement of one sequence, named once and mentioned
//! by the steps after it. The proposer says what each step is, over
//! values and the steps before it (`ProofPart`); the writer writes the terms,
//! and the term is read where the hole stands by the driver of a finished
//! term, so a step the rules refuse is refused here, before the hole is
//! solved. Nothing of it is trusted: the rules type the term as any
//! other.
//!
//! Time: O(the parts written), each value by its quote. Space: the term.

use luminus_rules_block_in_work::layer::HoldsWork;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_rules_typing::layer::HoldsTyping;
use luminus_rules_typing::reads::TypingReads;
use luminus_rules_typing::rules_only::OpenEntriesForRules;
use luminus_rules_typing::rules_only::ReadsBack;
use luminus_rules_typing::rules_only::SearchForRules;
use luminus_rules_typing::rules_only::ShapeForRules;
use luminus_rules_typing::rules_only::TypedPartsForRules;
use luminus_rules_typing::rules_only::TypesForRules;
use luminus_rules_typing::rules_only::WalkForRules;
use luminus_terms::{
    Binder, BinderLevel, Bound, Class, Default, Inferable, Kind, Term, Unknown, Variable,
};
use luminus_values::value::ValueForm;

use crate::layer::Writing;
use crate::value::{Environment, Local, Value};
use crate::writes::Unwritten;
use luminus_rules_block_in_work::layer::Nesting;
use luminus_rules_block_in_work::run::{Refusal, Wrong};
use luminus_rules_typing::layer::commit_if_ok;
use luminus_rules_typing::quote::{Escape, quote_abstracting, quote_within};
use luminus_rules_typing::search::Probe;

/// A part of a step of a proof.
#[derive(Clone, Debug)]
pub enum ProofPart {
    /// A value, written back: a hypothesis, a member, a type.
    Value(Value),
    /// The step in that place.
    Step(usize),
    /// A value applied to parts.
    Apply(Box<ProofPart>, Vec<ProofPart>),
    /// The field of that number of a part.
    Field(Box<ProofPart>, u32),
    /// A function of the binders, each a new variable (`proof_binder`)
    /// of its type, which the values of the body and of the types after
    /// it may mention, of the kind of the function type it is a value of:
    /// a lambda has the kind of the type expected of it
    /// (`language/theory.md`, Three kinds of function), so one for a
    /// tracked function type counts its tokens.
    Function {
        kind: Kind,
        binders: Vec<PartBinder>,
        body: Box<ProofPart>,
    },
    /// A function type of the binders, as `Function`.
    FunctionType {
        binders: Vec<PartBinder>,
        result: Box<ProofPart>,
    },
    /// A tuple of parts.
    Tuple(Vec<ProofPart>),
    /// A tuple type of the binders, as `Function`: the fields.
    TupleType { binders: Vec<PartBinder> },
    /// The `match` with no branch on a part, at the type `motive`: a part
    /// of `Empty`, or of an equation no constructor fits.
    NoBranch {
        scrutinee: Box<ProofPart>,
        motive: Box<ProofPart>,
    },
    /// A decided hole, closed over the locals it reads.
    Decided(Box<DecidedPart>),
    /// A `cast` of a value from one type to another along a proof that
    /// they are equal.
    Cast {
        from: Box<ProofPart>,
        to: Box<ProofPart>,
        proof: Box<ProofPart>,
        value: Box<ProofPart>,
    },
    /// Steps of its own, each a statement of one sequence, and its value:
    /// the body of a function a proof writes, whose steps read its
    /// binders. A step inside it names a step of its own.
    Sequence {
        steps: Vec<ProofStep>,
        result: Box<ProofPart>,
    },
    /// A proof by cases: the `match` on a variable, at the type `motive`,
    /// which reads no value of it, with a branch for each constructor, in
    /// which the variable is that constructor at the fields, and each
    /// hypothesis the rule binds there holds. Where the variable stands
    /// for a value that is no variable (`TakenOver`), the `match` is on
    /// that value.
    Cases {
        scrutinee: Local,
        motive: Box<ProofPart>,
        branches: Vec<ProofCase>,
        over: Option<Box<TakenOver>>,
    },
}

/// What a proof by cases on a value that is no variable was searched
/// under (`luminus_checker_search`, `cases.rs`, `generalized`): the value the
/// variable of the cases stands for, the variable that stands for the
/// equation of the two, the hypotheses read over the variable, each a
/// binder with its proof, and `.Reflexivity` of the value. It is written
/// as the `match` on the value, its motive the function type of those
/// binders to the motive of the cases, applied to their proofs; each
/// branch is the function of the binders at its constructor, and binds
/// the equation of the value and its constructor as the equation's
/// variable where the rule of a `match` binds it there. Where the rule
/// solves it, the value is that constructor in the branch by conversion,
/// and the equation's variable is `.Reflexivity`. A `match` on a value that waits is stuck, so the value
/// of the proof is written back as this term: the function of the
/// variable called on the value would reduce, and its binders would hold
/// the hypotheses at their own types and not at the constructor of each
/// branch. Lean's matchers and Agda's with-functions are auxiliary
/// definitions for the same reason, that a call of one that waits stays
/// as written.
#[derive(Clone, Debug)]
pub struct TakenOver {
    pub value: Value,
    pub equation: Local,
    pub binders: Vec<PartBinder>,
    pub arguments: Vec<ProofPart>,
    pub reflexivity: Value,
}

/// A binder a part writes: its variable (`proof_binder`), its type and
/// its mark.
pub type PartBinder = (Local, ProofPart, Option<Class>);

/// A decided hole (`typing/decided.rs`): its goal, closed, with what it
/// is applied to before its hypotheses (`Check::closed_goal`), the
/// hypotheses at the types the goal holds, and the words of its
/// certificate (`Check::closed_decided`).
#[derive(Clone, Debug)]
pub struct DecidedPart {
    pub goal: crate::writes::ClosedGoal,
    pub hypotheses: Vec<Value>,
    pub certificate: Vec<u32>,
}

/// A branch of a proof by cases: the number of its constructor, a new
/// variable for each field and for each hypothesis the rule binds after
/// them, as the probe of its constructor gives them (`Check::probe`),
/// which its parts may mention, and the steps of its proof and its value,
/// whose places are its own.
#[derive(Clone, Debug)]
pub struct ProofCase {
    pub number: luminus_terms::ConstructorNumber,
    pub fields: Vec<Local>,
    pub hypotheses: Vec<Local>,
    pub steps: Vec<ProofStep>,
    pub result: ProofPart,
}

/// A binder of a function a proof is written under: its variable
/// (`proof_binder`), its type and its mark.
pub type ProofBinder = (Local, Value, Option<Class>);

/// A step: the statement `name: type_ = value`. Where it `names` a
/// variable (`proof_binder`), a value after it that mentions the variable
/// is written as the step's name: a fact a proof found as parts stands so
/// among the hypotheses of a value.
#[derive(Clone, Debug)]
pub struct ProofStep {
    pub type_: ProofPart,
    pub value: ProofPart,
    pub names: Option<Local>,
}

impl<'s> Writing<'_, 's> {
    /// A new variable of a type, for a binder of a function a proof
    /// writes (`ProofPart::Function`).
    pub fn proof_binder(&mut self, type_: Value) -> Local {
        self.typing().new_variable(type_)
    }

    /// Whether the scrutinee of a `match` occurs in a type, as the motive
    /// read off it abstracts it (`quote_abstracting`), asked where no
    /// binder of the motive is open yet: under one of its own, which is
    /// given up with what was written. O(the type), one comparison for
    /// each value in it that waits.
    ///
    /// # Errors
    ///
    /// What quote escapes for.
    pub fn occurs_in(&mut self, type_: Value, scrutinee: Value) -> Result<bool, Escape> {
        let depth = self.writer.builder.depth();
        let variable = self.writer.builder.bind();
        let abstracted = quote_abstracting(
            &mut self.typing(),
            type_,
            scrutinee,
            variable.level(),
            &[],
            &[],
        );
        self.writer.builder.abandon(depth);
        Ok(abstracted?.occurs)
    }

    /// A value with each value in it that converts with `scrutinee` read
    /// as `variable`, where a proof by cases on a value that is no
    /// variable takes it over (`language/proofs.md`, Decided holes,
    /// Cases): the type of a hypothesis, or an address the search for
    /// tokens reads in each case. None where nothing in it converts with
    /// the scrutinee. Each value of `through` is read as the weak head it
    /// is given with: those the walk that found the scrutinee unfolded on
    /// its way to it, as it read them (`luminus_checker_search`,
    /// `cases.rs`, `waited`), so a hypothesis that reads the scrutinee
    /// only once a call in it unfolds is read over the variable there, as
    /// the text asks of each hypothesis that reads it. Each local of
    /// `opened` is a variable the caller made that is no name of the
    /// scope, as a binder of a goal a search opened: one that the value
    /// reads outside the scrutinee, as the default branch of a `match`
    /// reads it in the type of its hypothesis, is written as a binder of
    /// its own. It is written once with the scrutinee and those locals as
    /// binders and read again with the variable and the locals for them,
    /// and the binders are closed: nothing is left written. That term is
    /// typed again with those for its binders, and the answer is none
    /// where it does not type: an array taken over by the list of its cells where an array
    /// is asked, and, at the scrutinee's own type, a call whose later
    /// argument's type reads the scrutinee too, as `at_offset(a, e)` with
    /// `a: Pointer(Array(T, e))`, since `a` is not read over the variable.
    /// So what is read over the variable is what a rule typed, as Lean's
    /// `generalize` asks `isTypeCorrect` and Rocq's `abstract_list_all`
    /// types the abstraction again. O(the value and `opened`), and one
    /// comparison for each value in it that waits.
    ///
    /// # Errors
    ///
    /// What quote escapes for.
    pub fn over_variable(
        &mut self,
        value: Value,
        scrutinee: Value,
        variable: Local,
        through: &[(Value, Value)],
        opened: &[Local],
    ) -> Result<Option<Value>, Escape> {
        let environment = self.writer.environment_now();
        let depth = self.writer.builder.depth();
        let bound = self.writer.builder.bind();
        let naming: Vec<(Local, BinderLevel)> = opened
            .iter()
            .map(|&local| (local, self.writer.builder.bind().level()))
            .collect();
        let abstracted = quote_abstracting(
            &mut self.typing(),
            value,
            scrutinee,
            bound.level(),
            through,
            &naming,
        );
        self.writer.builder.abandon(depth);
        let abstracted = abstracted?;
        if !abstracted.occurs {
            return Ok(None);
        }
        let abstracted = abstracted.family;
        let binders = 1 + opened.len();
        let frame = self.machine.values().frame(environment, binders);
        let given = std::iter::once(variable).chain(opened.iter().copied());
        for (position, local) in (0u32..).zip(given) {
            self.machine
                .values()
                .give_in_frame(frame, position, Value::local(local));
        }
        let over_environment = Environment::of(environment, frame, binders as u32);
        let over = self.working().evaluate(abstracted, over_environment)?;
        let typed = commit_if_ok(self, |writing| {
            writing.typing().read_at(
                abstracted,
                over_environment,
                luminus_rules_typing::entries::ReadAs::Inferred,
                false,
            )
        });
        match typed {
            Ok(_) => Ok(Some(over)),
            Err(_) => Ok(None),
        }
    }

    /// The declared type of the member at the head of a value, a member
    /// that never unfolds at its arguments or a call of a definition, as
    /// the mention the value holds reads it, at its instance and its
    /// site: for the head a proposer reads off a value. None for any
    /// other value.
    ///
    /// # Errors
    ///
    /// What reading the declared type refuses.
    // tidy(as_it_stands): the value of a proof the search found, as written
    pub fn head_type(&mut self, value: Value) -> Result<Option<Value>, Wrong> {
        let value = self.machine.force(self.writer, value)?;
        // The value of a proof found, as written.
        let mention = match value.as_it_stands().application(self.machine.region()) {
            Some(node) => node.mention(),
            None => match value.as_it_stands() {
                ValueForm::Neutral(neutral) => {
                    let head = self.machine.region()[neutral].head();
                    match self.machine.region().member_called(head) {
                        Some(mention) => mention,
                        None => return Ok(None),
                    }
                }
                // A member applied is read above.
                ValueForm::Rigid(_)
                | ValueForm::Constructed(_)
                | ValueForm::Sort(..)
                | ValueForm::FunctionType(_)
                | ValueForm::Function(_)
                | ValueForm::TupleType(_)
                | ValueForm::Tuple(_)
                | ValueForm::Local(_)
                | ValueForm::Unknown(_)
                | ValueForm::Suspended(_)
                | ValueForm::Over(_)
                | ValueForm::Literal(_) => return Ok(None),
            },
        };
        Ok(Some(self.machine.declared_type(self.writer, mention)?))
    }

    /// A new variable that only names a binder a proof writes whose type
    /// the proposer writes as parts (`ProofPart::TupleType`): no rule reads
    /// a value over it, and the term states the type of the binder.
    pub fn proof_name(&mut self) -> Local {
        self.proof_binder(Value::sort(None))
    }

    /// Solves a hole by a proof: under the binders of `parameters`, each
    /// with its mark, where its type is a function type and they are its
    /// binders, one function for each function type in turn, of the kind
    /// of that type, a function type to a function type among them, the
    /// sequence of the steps whose value is `result`. The term is checked
    /// against the type of the hole where the hole stands, as the driver
    /// of a finished term checks it, and solves the hole where it has that type; what
    /// writing did is given up where it has not.
    ///
    /// # Errors
    ///
    /// What the rules refuse of the term written: a fault of whoever
    /// proposed it.
    pub fn solve_proof(
        &mut self,
        unknown: Unknown,
        parameters: &[Vec<ProofBinder>],
        steps: &[ProofStep],
        result: &ProofPart,
    ) -> Result<Result<(), Escape>, Refusal> {
        let goal = self.entries.type_of(unknown).ok_or(Wrong::malformed())?;
        let checked = commit_if_ok(self, |writing| {
            let term = writing
                .written_proof(unknown, goal, parameters, steps, result)
                .map_err(Unwritten::Escape)?;
            let home = writing
                .entry_environment(unknown)
                .ok_or_else(|| Unwritten::Refused(Wrong::malformed().into()))?;
            writing.count.enter_erased();
            // Checked against the type of the hole: a proof of what
            // conversion makes of it, as a congruence to a call that
            // computes to a value. It stands where the hole does, so it is
            // taken where it is read, as a term read back is (`read_back`).
            let read = writing.typing().check_term(term.term(), home, goal);
            if let Ok(read) = &read {
                writing.typing().stands_inside(read);
            }
            writing.count.leave();
            let read = read.map_err(|refusal| Unwritten::Refused(refusal.bare()))?;
            Ok((term, read))
        });
        let (term, read) = match Unwritten::answer(checked)? {
            Ok(checked) => checked,
            Err(escape) => return Ok(Err(escape)),
        };
        self.working().fill_entry(
            unknown,
            term,
            luminus_rules_typing::entries::Showing::part(&read),
        )?;
        Ok(Ok(()))
    }

    /// The term of a proof, in the scope of the hole: the function of the
    /// parameters where there are any, as a term that infers, bound with
    /// the type of the hole where it only checks (`solution_of`).
    fn written_proof(
        &mut self,
        unknown: Unknown,
        goal: Value,
        parameters: &[Vec<ProofBinder>],
        steps: &[ProofStep],
        result: &ProofPart,
    ) -> Result<Inferable, Escape> {
        let kinds = self.kinds_of_parameters(goal, parameters)?;
        let depth = self.writer.builder.unknown_depth(unknown);
        let detached = self.writer.builder.detach(depth);
        let written = (|| -> Result<Term, Escape> {
            let mut naming: Vec<(Local, BinderLevel)> = Vec::new();
            let mut functions = Vec::with_capacity(parameters.len());
            for group in parameters {
                let mut binders = Vec::with_capacity(group.len());
                for &(local, type_, mark) in group {
                    let type_ = self.proof_part(unknown, &ProofPart::Value(type_), &naming, &[])?;
                    let variable = self.writer.builder.bind();
                    let level = variable.level();
                    naming.push((local, level));
                    binders.push((
                        variable,
                        Binder {
                            mark,
                            ..binder(type_)
                        },
                    ));
                }
                functions.push(binders);
            }
            let mut body = self.proof_body(unknown, steps, result, &naming)?;
            // The innermost function first.
            for (binders, kind) in functions.iter().zip(&kinds).rev() {
                body = self.writer.builder.function(*kind, binders, body);
            }
            Ok(body)
        })();
        self.writer.builder.attach(detached);
        self.solution_of(unknown, written?, goal)
    }

    /// The kind of each function type the groups of `parameters` are the
    /// binders of, from the outermost: the type of the hole, and then the
    /// result of each at the binders of its group. A lambda has the kind
    /// of the type expected of it, so a proof of a tracked function type
    /// is tracked and counts its tokens wherever it stands
    /// (`language/theory.md`, Three kinds of function). O(the binders).
    fn kinds_of_parameters(
        &mut self,
        goal: Value,
        parameters: &[Vec<ProofBinder>],
    ) -> Result<Vec<Kind>, Escape> {
        let mut kinds = Vec::with_capacity(parameters.len());
        let mut type_ = goal;
        for group in parameters {
            let mut telescope = self.converting().telescope(type_)?;
            kinds.push(self.converting().telescope_kind(&telescope)?);
            for &(local, _, _) in group {
                self.converting()
                    .give(&mut telescope, Value::local(local))?;
            }
            type_ = self.converting().result(&telescope)?;
        }
        Ok(kinds)
    }

    /// The steps of a proof, each a statement of one sequence, and its
    /// value: the value alone where there is no step.
    fn proof_body(
        &mut self,
        unknown: Unknown,
        steps: &[ProofStep],
        result: &ProofPart,
        naming: &[(Local, BinderLevel)],
    ) -> Result<Term, Escape> {
        let mut statements = Vec::with_capacity(steps.len());
        let mut variables = Vec::with_capacity(steps.len());
        let mut naming = naming.to_vec();
        for step in steps {
            let type_ = self.proof_part(unknown, &step.type_, &naming, &variables)?;
            let value = self.proof_part(unknown, &step.value, &naming, &variables)?;
            let variable = self.writer.builder.bind();
            if let Some(local) = step.names {
                let level = variable.level();
                naming.push((local, level));
            }
            variables.push(variable);
            statements.push(Bound::Bind {
                name: (variable, None),
                type_,
                mark: None,
                constant: false,
                value,
            });
        }
        let result = self.proof_part(unknown, result, &naming, &variables)?;
        let builder = &mut self.writer.builder;
        Ok(if steps.is_empty() {
            result
        } else {
            builder.sequence(&statements, result)
        })
    }

    /// A part written where the builder stands, each local of `naming`
    /// as the binder at the level beside it and each step as its name.
    fn proof_part(
        &mut self,
        unknown: Unknown,
        part: &ProofPart,
        naming: &[(Local, BinderLevel)],
        steps: &[Variable],
    ) -> Result<Term, Escape> {
        // A part nests as the proof the proposer wrote nests: a level of
        // the stack for each.
        self.nested(|check| check.part_level(unknown, part, naming, steps))
    }

    /// A part written where the rules infer, of that class (`luminus_terms`,
    /// `inferable.rs`); one that only checks is refused there as the rules
    /// refuse it.
    fn inferred_part(
        &mut self,
        unknown: Unknown,
        part: &ProofPart,
        naming: &[(Local, BinderLevel)],
        steps: &[Variable],
    ) -> Result<Inferable, Escape> {
        let term = self.proof_part(unknown, part, naming, steps)?;
        Ok(self.typing().inferring_term(term)?)
    }

    // tidy(decides branch_with): a proof by cases on a variable, its hypotheses those of the probe
    // (`case_binders`)
    fn part_level(
        &mut self,
        unknown: Unknown,
        part: &ProofPart,
        naming: &[(Local, BinderLevel)],
        steps: &[Variable],
    ) -> Result<Term, Escape> {
        match part {
            ProofPart::Value(value) => quote_within(&mut self.typing(), *value, unknown, naming),
            ProofPart::Step(place) => {
                let variable = *steps.get(*place).ok_or(Wrong::malformed())?;
                Ok(self.writer.builder.variable(variable).term())
            }
            ProofPart::Apply(callee, arguments) => {
                let callee = self.inferred_part(unknown, callee, naming, steps)?;
                let mut written = Vec::with_capacity(arguments.len());
                for argument in arguments {
                    written.push(self.proof_part(unknown, argument, naming, steps)?);
                }
                Ok(self.writer.builder.application(callee, &written).term())
            }
            ProofPart::Field(of, field) => {
                let of = self.inferred_part(unknown, of, naming, steps)?;
                Ok(self.writer.builder.projection(of, *field).term())
            }
            ProofPart::Function {
                kind,
                binders,
                body,
            } => {
                let (binders, naming) = self.part_binders(unknown, binders, naming, steps)?;
                let body = self.proof_part(unknown, body, &naming, steps)?;
                Ok(self.writer.builder.function(*kind, &binders, body))
            }
            ProofPart::FunctionType { binders, result } => {
                let (binders, naming) = self.part_binders(unknown, binders, naming, steps)?;
                let result = self.proof_part(unknown, result, &naming, steps)?;
                Ok(self
                    .writer
                    .builder
                    .function_type(Kind::Erased, &binders, result)
                    .term())
            }
            ProofPart::Tuple(fields) => {
                let mut written = Vec::with_capacity(fields.len());
                for field in fields {
                    written.push(self.proof_part(unknown, field, naming, steps)?);
                }
                Ok(self.writer.builder.tuple(&written))
            }
            ProofPart::TupleType { binders } => {
                let (binders, _) = self.part_binders(unknown, binders, naming, steps)?;
                Ok(self.writer.builder.tuple_type(&binders).term())
            }
            ProofPart::Cases {
                scrutinee,
                motive,
                branches,
                over: Some(over),
            } => self.cases_over(unknown, (*scrutinee, motive, branches), over, naming, steps),
            ProofPart::Cases {
                scrutinee,
                motive,
                branches,
                over: None,
            } => {
                let taken = *scrutinee;
                let scrutinee = self.inferred_part(
                    unknown,
                    &ProofPart::Value(Value::local(taken)),
                    naming,
                    steps,
                )?;
                let variable = self.writer.builder.bind();
                let motive = self.proof_part(unknown, motive, naming, steps)?;
                let motive = self.writer.builder.branch(&[(variable, None)], motive);
                let mut written = Vec::with_capacity(branches.len());
                let type_ = self.local_type(taken);
                for case in branches {
                    // A branch is written under what it learned, as it was
                    // searched: a local its refinement defines is written
                    // as its value, and the fields of the probe are the
                    // branch's fields as those of the search are.
                    let environment = self.writer.environment_now();
                    let Some(probe) = self.typing().probe(
                        type_,
                        Value::local(taken),
                        case.number,
                        environment,
                    )?
                    else {
                        return Err(Wrong::malformed().into());
                    };
                    let branch = self.nested(|check| -> Result<_, Escape> {
                        let mut naming = naming.to_vec();
                        let (names, stated) =
                            check.case_binders(unknown, case, &[&probe], &mut naming, steps)?;
                        // The steps of a branch are its own.
                        let body = check.proof_body(unknown, &case.steps, &case.result, &naming)?;
                        Ok(check.writer.builder.branch_with(&names, &stated, body))
                    });
                    self.typing().unprobe(probe);
                    written.push((case.number, branch?));
                }
                Ok(self
                    .writer
                    .builder
                    .case(luminus_terms::CaseBound {
                        scrutinee,
                        motive,
                        arms: luminus_terms::ArmsBound::Constructors {
                            branches: written.into_iter().collect(),
                            default: None,
                        },
                    })
                    .term())
            }
            // Its steps are its own.
            ProofPart::Sequence { steps: own, result } => {
                self.nested(|check| check.proof_body(unknown, own, result, naming))
            }
            ProofPart::Decided(decided) => self.closed_decided(unknown, decided, naming),
            ProofPart::Cast {
                from,
                to,
                proof,
                value,
            } => {
                let from = self.proof_part(unknown, from, naming, steps)?;
                let to = self.proof_part(unknown, to, naming, steps)?;
                let proof = self.inferred_part(unknown, proof, naming, steps)?;
                let value = self.proof_part(unknown, value, naming, steps)?;
                Ok(self.writer.builder.cast(from, to, proof, value).term())
            }
            ProofPart::NoBranch { scrutinee, motive } => {
                let scrutinee = self.inferred_part(unknown, scrutinee, naming, steps)?;
                let variable = self.writer.builder.bind();
                let motive = self.proof_part(unknown, motive, naming, steps)?;
                let builder = &mut self.writer.builder;
                let motive = builder.branch(&[(variable, None)], motive);
                Ok(builder
                    .case(luminus_terms::CaseBound {
                        scrutinee,
                        motive,
                        arms: luminus_terms::ArmsBound::Constructors {
                            branches: std::collections::BTreeMap::new(),
                            default: None,
                        },
                    })
                    .term())
            }
        }
    }

    /// A proof by cases on a value that is no variable, as `TakenOver`
    /// says: the `match` on the value, applied to the proofs of the
    /// hypotheses. Each branch is written under the probe of the variable
    /// that stood for the value, as it was searched, so the types of the
    /// equation and of the binders read the constructor at the fields.
    // tidy(decides branch_with): a proof by cases on a value, its hypotheses those of the probe of
    // the value
    fn cases_over(
        &mut self,
        unknown: Unknown,
        (taken, motive, branches): (Local, &ProofPart, &[ProofCase]),
        over: &TakenOver,
        naming: &[(Local, BinderLevel)],
        steps: &[Variable],
    ) -> Result<Term, Escape> {
        let scrutinee =
            self.inferred_part(unknown, &ProofPart::Value(over.value), naming, steps)?;
        // The motive: at the variable of the rule, the function type of the
        // binders to the motive of the cases.
        let variable = self.writer.builder.bind();
        let level = variable.level();
        let mut inside = naming.to_vec();
        inside.push((taken, level));
        let (binders, inside) = self.part_binders(unknown, &over.binders, &inside, steps)?;
        let result = self.proof_part(unknown, motive, &inside, steps)?;
        let builder = &mut self.writer.builder;
        let function_type = builder.function_type(Kind::Erased, &binders, result);
        let motive = builder.branch(&[(variable, None)], function_type);
        let type_ = self.local_type(taken);
        let mut written = Vec::with_capacity(branches.len());
        for case in branches {
            let environment = self.writer.environment_now();
            let Some(probe) =
                self.typing()
                    .probe(type_, Value::local(taken), case.number, environment)?
            else {
                return Err(Wrong::malformed().into());
            };
            // What the rule binds where the `match` on the value is
            // checked: the hypotheses of the variable's branch, and the
            // equation of the value and the constructor last, unless it
            // solved it. A constructor that does not fit the value needs
            // no branch.
            let on_value = match self
                .typing()
                .probe(type_, over.value, case.number, environment)
            {
                Ok(Some(on_value)) => on_value,
                Ok(None) => {
                    self.typing().unprobe(probe);
                    continue;
                }
                Err(refusal) => {
                    self.typing().unprobe(probe);
                    return Err(refusal.bare().into());
                }
            };
            let stated = match on_value.hypotheses.len().checked_sub(case.hypotheses.len()) {
                Some(1) => Some(true),
                Some(0) => Some(false),
                _ => None,
            };
            let branch = self.nested(|check| -> Result<_, Escape> {
                let stated = stated.ok_or(Wrong::malformed())?;
                let mut naming = naming.to_vec();
                let (mut names, mut types) =
                    check.case_binders(unknown, case, &[&probe, &on_value], &mut naming, steps)?;
                // The equation of the value and its constructor, under the
                // fields: the variable's, at the constructor.
                let equation_type = check.local_type(over.equation);
                let equation_type =
                    check.proof_part(unknown, &ProofPart::Value(equation_type), &naming, steps)?;
                let solved = if stated {
                    let equation = check.writer.builder.bind();
                    let level = equation.level();
                    naming.push((over.equation, level));
                    names.push((equation, None));
                    types.push(equation_type);
                    None
                } else {
                    let reflexivity = check.proof_part(
                        unknown,
                        &ProofPart::Value(over.reflexivity),
                        &naming,
                        steps,
                    )?;
                    let equation = check.writer.builder.bind();
                    let level = equation.level();
                    naming.push((over.equation, level));
                    Some((equation, equation_type, reflexivity))
                };
                let (binders, naming) =
                    check.part_binders(unknown, &over.binders, &naming, steps)?;
                let body = check.proof_body(unknown, &case.steps, &case.result, &naming)?;
                let builder = &mut check.writer.builder;
                let mut function = builder.function(Kind::Erased, &binders, body);
                if let Some((equation, type_, value)) = solved {
                    let statement = Bound::Bind {
                        name: (equation, None),
                        type_,
                        mark: None,
                        constant: false,
                        value,
                    };
                    function = builder.sequence(&[statement], function);
                }
                Ok(builder.branch_with(&names, &types, function))
            });
            self.typing().unprobe(on_value);
            self.typing().unprobe(probe);
            written.push((case.number, branch?));
        }
        let mut arguments = Vec::with_capacity(over.arguments.len());
        for argument in &over.arguments {
            arguments.push(self.proof_part(unknown, argument, naming, steps)?);
        }
        let builder = &mut self.writer.builder;
        let matched = builder.case(luminus_terms::CaseBound {
            scrutinee,
            motive,
            arms: luminus_terms::ArmsBound::Constructors {
                branches: written.into_iter().collect(),
                default: None,
            },
        });
        Ok(builder.application(matched, &arguments).term())
    }

    /// What a branch of a proof by cases binds, bound where the builder
    /// stands: a binder for each field, which names the case's field and
    /// the field of each probe of its constructor at that place, then one
    /// for each hypothesis the probe gives, of the type the case states
    /// for it, written under the fields. The names and the types of the
    /// hypotheses; `Malformed` where the case states other hypotheses
    /// than the rule binds (`Probe::hypotheses`).
    #[allow(clippy::type_complexity)]
    fn case_binders(
        &mut self,
        unknown: Unknown,
        case: &ProofCase,
        probes: &[&Probe],
        naming: &mut Vec<(Local, BinderLevel)>,
        steps: &[Variable],
    ) -> Result<(Vec<(Variable, Option<luminus_terms::Name>)>, Vec<Term>), Escape> {
        let Some(rule) = probes.first() else {
            return Err(Wrong::malformed().into());
        };
        if rule.hypotheses.len() != case.hypotheses.len() {
            return Err(Wrong::malformed().into());
        }
        let mut names = Vec::with_capacity(case.fields.len() + case.hypotheses.len());
        for (position, local) in case.fields.iter().enumerate() {
            let variable = self.writer.builder.bind();
            let level = variable.level();
            naming.push((*local, level));
            for probe in probes {
                if let Some(again) = probe.fields.get(position).copied() {
                    naming.push((again, level));
                }
            }
            names.push((variable, None));
        }
        let mut types = Vec::with_capacity(case.hypotheses.len());
        for &hypothesis in &case.hypotheses {
            let type_ = self.local_type(hypothesis);
            types.push(self.proof_part(unknown, &ProofPart::Value(type_), naming, steps)?);
            let variable = self.writer.builder.bind();
            let level = variable.level();
            naming.push((hypothesis, level));
            names.push((variable, None));
        }
        Ok((names, types))
    }

    /// The binders of a function or a function type a part writes, each
    /// bound after its type, and the naming with them.
    #[allow(clippy::type_complexity)]
    fn part_binders(
        &mut self,
        unknown: Unknown,
        binders: &[PartBinder],
        naming: &[(Local, BinderLevel)],
        steps: &[Variable],
    ) -> Result<(Vec<(Variable, Binder)>, Vec<(Local, BinderLevel)>), Escape> {
        let mut naming = naming.to_vec();
        let mut written = Vec::with_capacity(binders.len());
        for (local, type_, mark) in binders {
            let type_ = self.proof_part(unknown, type_, &naming, steps)?;
            let variable = self.writer.builder.bind();
            let level = variable.level();
            naming.push((*local, level));
            written.push((
                variable,
                Binder {
                    mark: *mark,
                    ..binder(type_)
                },
            ));
        }
        Ok((written, naming))
    }
}

/// A binder of a function a proof writes: erased, with no name and no
/// default.
fn binder(type_: Term) -> Binder {
    Binder {
        type_,
        name: None,
        mark: None,
        constant: false,
        default: Default::Written,
    }
}

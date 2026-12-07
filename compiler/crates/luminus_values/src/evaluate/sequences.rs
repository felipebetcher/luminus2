//! Sequences and `match`: a sequence evaluated from a statement on, a
//! case taken up with the value it takes apart, the branch it enters,
//! and a call of a label.
//!
//! A sequence is evaluated in a loop: one frame holds the names of all its
//! statements, each statement is evaluated in order into its slots, with
//! the names before it visible, and the result goes on in the same loop.
//! The environment of the statement after `i` names is that frame with `i`
//! of its values visible, so no environment is copied and a name of the
//! sequence is found in one step. O(the statements) in time and in space,
//! and no nesting for their number. The value of a statement is computed
//! when the statement is reached, with no definition opened, so reading a
//! name later never computes through the names before it. The same layout
//! serves the rules of a sequence (`luminus_rules_typing`, `scope.rs`), which give each slot a
//! binding: a local that has the value.
//!
//! A sequence that stops at a case is taken up from there once the value
//! the case takes apart is known (`sequence_taken_up`).

use crate::evaluate::machine::{Control, Pending};
use crate::evaluate::state::State;
use crate::limits::Wrong;
use crate::value::{
    Arguments, ClosureNode, Elimination, Environment, Frame, Head, Instance, Value,
};
use luminus_terms::TermBuilder;
use luminus_terms::{
    BranchForm, Case, CaseAt, ConstructorNumber, Read, SequenceStatement, Statements, Taker, Term,
};

impl<'s> State<'s> {
    /// A frame for the names of a sequence, inside an environment; none
    /// for a sequence that binds none.
    pub(super) fn names(&mut self, environment: Environment, slots: u32) -> Option<Frame> {
        (slots > 0).then(|| self.region.nodes.frame(environment, slots as usize))
    }

    /// A sequence from one of its statements on, the first where no
    /// cursor is given: each statement is evaluated into its names, and
    /// the result goes on. `closure` is the sequence in the environment
    /// around it, `frame` holds its names, of which `given` have their
    /// values, and `taken` is the value of the statement at `cursor`
    /// where it is known already, forced where the statement takes it
    /// apart. A statement whose value is not known waits for it on the
    /// machine's stack. A case that takes apart a value which waits stops
    /// the sequence there, as a neutral. A case whose value is of a
    /// constructor that is not its rest's ends the sequence in that
    /// branch.
    pub(super) fn sequence_from(
        &mut self,
        work: &TermBuilder<'s>,
        (closure, statements, result): (ClosureNode, Statements<'_>, Term),
        frame: Option<Frame>,
        mut given: u32,
        cursor: Option<u32>,
        mut taken: Option<Value>,
    ) -> Result<Control, Wrong> {
        let ClosureNode {
            instance,
            term,
            environment,
        } = closure;
        let slots = statements.slots();
        let within = |given| match frame {
            Some(frame) => Environment::of(environment, frame, given),
            None => environment,
        };
        let mut cursor = cursor.map_or(statements.start(), |word| statements.at(word));
        while let Some((statement, next)) = statements.read(cursor) {
            let inside = within(given);
            let written = match statement {
                SequenceStatement::Bind { value, .. } => value,
                SequenceStatement::Open { value, .. } => value.term(),
                SequenceStatement::Case(take) => take.scrutinee.term(),
                // A join point is its head: nothing of it runs here. A
                // label's entry is the value of the sequence from here,
                // and a call of it goes on with the rest.
                SequenceStatement::Join { value, ends, .. } => {
                    let frame = frame.ok_or(Wrong::malformed())?;
                    let sequence = self.region.nodes.closure(ClosureNode {
                        instance,
                        term,
                        environment: inside,
                    });
                    let head =
                        self.region
                            .nodes
                            .neutral(Head::Join(sequence, cursor.word()), None, None);
                    self.region.give_in_frame(frame, given, head);
                    given += 1;
                    if let luminus_terms::Ends::Rest(_) = ends {
                        return Ok(Control::Enter(ClosureNode {
                            instance,
                            term: value,
                            environment: Environment::of(environment, frame, given),
                        }));
                    }
                    cursor = next;
                    continue;
                }
            };
            let Some(value) = taken.take() else {
                // A statement that binds names for the next is a step.
                self.step()?;
                let reads = !statement.bind().is_some();
                self.pending.push(Pending::Statement {
                    closure,
                    names: frame,
                    given,
                    cursor: cursor.word(),
                    slots,
                    reads,
                });
                let at = ClosureNode {
                    instance,
                    term: written,
                    environment: inside,
                };
                // The value a case takes apart is read at once.
                return Ok(match statement.case() {
                    Some(_) => self.held_or_entered(work, at),
                    None => Control::Enter(at),
                });
            };
            match statement {
                SequenceStatement::Bind { .. } => {
                    let frame = frame.ok_or(Wrong::malformed())?;
                    self.region.give_in_frame(frame, given, value);
                    given += 1;
                }
                SequenceStatement::Join { .. } => return Err(Wrong::malformed()),
                SequenceStatement::Open { names, .. } => {
                    let fields = names.len() as u32;
                    for field in 0..fields {
                        let projected = self.field(work, value, field)?;
                        let frame = frame.ok_or(Wrong::malformed())?;
                        self.region.give_in_frame(frame, given + field, projected);
                    }
                    given += fields;
                }
                SequenceStatement::Case(take) => {
                    let (number, fields_given) = match self.taken(work, value)? {
                        Some(taken) => taken,
                        None => {
                            let stopped = self.region.nodes.closure(ClosureNode {
                                instance,
                                term,
                                environment: inside,
                            });
                            let waits = Elimination::Case(stopped, cursor.word());
                            return Ok(Control::Return(self.eliminated(value, waits)?));
                        }
                    };
                    if take.rest.constructor != number {
                        let taken = (number, fields_given);
                        let case = CaseAt::Statement(take);
                        return self.branch_entered(work, instance, case, inside, taken);
                    }
                    let rest = take.rest;
                    let fields = (rest.names.len() - rest.hypotheses.len()) as u32;
                    let of_fields = fields_given.first(fields).ok_or(Wrong::malformed())?;
                    let frame = frame.ok_or(Wrong::malformed())?;
                    for field in 0..fields {
                        let value = self.region.argument(of_fields, field);
                        let value = value.ok_or(Wrong::malformed())?;
                        self.region.give_in_frame(frame, given + field, value);
                    }
                    given += fields;
                    self.hypotheses(work, instance, environment, frame, given, rest.hypotheses)?;
                    given += rest.hypotheses.len() as u32;
                }
            }
            cursor = next;
        }
        if given != slots {
            return Err(Wrong::malformed());
        }
        Ok(Control::Enter(ClosureNode {
            instance,
            term: result,
            environment: within(slots),
        }))
    }

    /// A `match` taken up with the value it takes apart: the branch of
    /// its constructor, or, where the value is of none, the `match`
    /// stopped as a neutral over it. O(1) beside what the branch computes.
    pub(super) fn match_taken(
        &mut self,
        work: &TermBuilder<'s>,
        closure: ClosureNode,
        case: Case<'_>,
        value: Value,
    ) -> Result<Control, Wrong> {
        match self.taken(work, value)? {
            Some(taken) => {
                let case = CaseAt::Match(case);
                self.branch_entered(work, closure.instance, case, closure.environment, taken)
            }
            None => {
                let stopped = self.region.nodes.closure(closure);
                let waits = Elimination::Case(stopped, 0);
                Ok(Control::Return(self.eliminated(value, waits)?))
            }
        }
    }

    /// The branch a case takes for a value of the constructor of a number
    /// over its fields, entered in the environment of the case: the
    /// constructor's own, or the default. O(log branches).
    ///
    /// # Errors
    ///
    /// `Malformed` where nothing takes the constructor: the rule of the
    /// case found that no value of it reaches the case, and this one did.
    fn branch_entered(
        &mut self,
        work: &TermBuilder<'s>,
        instance: Instance,
        case: CaseAt<'_>,
        environment: Environment,
        (number, fields): (ConstructorNumber, Arguments),
    ) -> Result<Control, Wrong> {
        let branch = match case.taker(number) {
            Taker::Own(branch) | Taker::Default(branch) => branch,
            Taker::Rest(_) | Taker::Unreached => return Err(Wrong::malformed()),
        };
        let form = self.branch_form(work, instance, branch);
        Ok(Control::Enter(self.under_fields(
            work,
            instance,
            form,
            environment,
            fields,
        )?))
    }

    /// A sequence that stopped at a case, taken up now that the value the
    /// case takes apart is known. A value that is still of no constructor
    /// leaves the case where it stopped, a neutral over that value, with
    /// nothing of the sequence read or made: O(1). Otherwise the names
    /// bound before the case are copied into a frame of their own, since
    /// the frame they stand in may be taken up again at another value.
    /// O(those names) beside the statements that follow. A sequence with
    /// no names, and a `match`, are taken up where they stopped, with
    /// nothing made.
    pub(super) fn sequence_taken_up(
        &mut self,
        work: &TermBuilder<'s>,
        stopped: crate::value::Closure,
        cursor: u32,
        value: Value,
    ) -> Result<Control, Wrong> {
        if self.taken(work, value)?.is_none() {
            let waits = Elimination::Case(stopped, cursor);
            return Ok(Control::Return(self.eliminated(value, waits)?));
        }
        let node = self.region[stopped];
        let form = self.form(work, node.instance, node.term);
        if let Some(case) = form.case() {
            return self.match_taken(work, node, case, value);
        }
        let (statements, result) = form.sequence().ok_or(Wrong::malformed())?;
        let slots = statements.slots();
        if slots == 0 {
            let sequence = (node, statements, result);
            return self.sequence_from(work, sequence, None, 0, Some(cursor), Some(value));
        }
        let given = self.names_before(work, node, cursor)?;
        let (outside, frame) = self.names_copied(node.environment, given, slots)?;
        let closure = ClosureNode {
            environment: outside,
            ..node
        };
        let sequence = (closure, statements, result);
        self.sequence_from(
            work,
            sequence,
            Some(frame),
            given,
            Some(cursor),
            Some(value),
        )
    }

    /// A frame of `slots` names for a sequence taken up again, with the
    /// `given` names bound before copied into it, and the environment
    /// around the sequence: the names bound before stand in the frame of
    /// the sequence, and with none, `environment` is the one around it.
    /// O(those names).
    fn names_copied(
        &mut self,
        environment: Environment,
        given: u32,
        slots: u32,
    ) -> Result<(Environment, Frame), Wrong> {
        let before = match given {
            0 => None,
            _ => Some(environment.frame.ok_or(Wrong::malformed())?),
        };
        let outside = before.map_or(environment, |before| self.region[before].parent);
        let frame = self.region.nodes.frame(outside, slots as usize);
        for name in 0..given {
            let before = before.ok_or(Wrong::malformed())?;
            let bound = self
                .region
                .frame_value(before, name)
                .ok_or(Wrong::malformed())?;
            self.region.give_in_frame(frame, name, bound);
        }
        Ok((outside, frame))
    }

    /// A call of a label: the rest of its sequence, from the statement
    /// after it, with the label and its parameters bound to the call's
    /// arguments. The names bound before it are copied into a frame of
    /// their own, as for a sequence taken up again, since the label may
    /// be called on another path. O(those names) beside the statements
    /// that follow.
    pub(super) fn label_called(
        &mut self,
        work: &TermBuilder<'s>,
        sequence: crate::value::Closure,
        cursor: u32,
        label: crate::value::Neutral,
        arguments: Arguments,
    ) -> Result<Control, Wrong> {
        let stopped = self.region[sequence];
        let Some((statements, result)) = self.form(work, stopped.instance, stopped.term).sequence()
        else {
            return Err(Wrong::malformed());
        };
        let (_, next) = statements
            .read(statements.at(cursor))
            .ok_or(Wrong::malformed())?;
        // The environment of the names bound before the label is the
        // frame of the sequence with those names visible, or, with none,
        // the environment around the sequence.
        let given = self.names_before(work, stopped, cursor)?;
        let (outside, frame) = self.names_copied(stopped.environment, given, statements.slots())?;
        self.region
            .give_in_frame(frame, given, Value::neutral(label));
        for position in 0..arguments.count {
            let argument = self
                .region
                .argument(arguments, position)
                .ok_or(Wrong::malformed())?;
            self.region
                .give_in_frame(frame, given + 1 + position, argument);
        }
        let closure = ClosureNode {
            environment: outside,
            ..stopped
        };
        self.sequence_from(
            work,
            (closure, statements, result),
            Some(frame),
            given + 1 + arguments.count,
            Some(next.word()),
            None,
        )
    }

    /// How many names the statements of a sequence bind before the
    /// statement at a cursor; none before the case of a `match`. O(those
    /// statements).
    pub fn names_before(
        &self,
        work: &TermBuilder<'s>,
        sequence: ClosureNode,
        cursor: u32,
    ) -> Result<u32, Wrong> {
        let form = self.form(work, sequence.instance, sequence.term);
        if form.case().is_some() {
            return Ok(0);
        }
        let (statements, _) = form.sequence().ok_or(Wrong::malformed())?;
        let cursor = statements.at(cursor);
        let mut names = 0;
        let mut at = statements.start();
        while at != cursor {
            let (statement, next) = statements.read(at).ok_or(Wrong::malformed())?;
            names += statement.slots();
            at = next;
        }
        Ok(names)
    }

    /// A branch of a block read at an instance.
    pub fn branch_form<'a>(
        &self,
        work: &'a TermBuilder<'s>,
        instance: Instance,
        branch: luminus_terms::Branch,
    ) -> BranchForm<'a>
    where
        's: 'a,
    {
        match self.block(instance) {
            None => work.branch_form(branch),
            Some(block) => block.branch_form(branch),
        }
    }

    /// The body of a branch of a case on a value written with a
    /// constructor, at its fields.
    fn under_fields(
        &mut self,
        work: &TermBuilder<'s>,
        instance: Instance,
        form: luminus_terms::BranchForm<'_>,
        environment: Environment,
        fields: Arguments,
    ) -> Result<ClosureNode, Wrong> {
        let count = (form.names.len() - form.hypotheses.len()) as u32;
        let fields = fields.first(count).ok_or(Wrong::malformed())?;
        Ok(ClosureNode {
            instance,
            term: form.body,
            environment: self.under_names(work, instance, environment, fields, form)?,
        })
    }
}

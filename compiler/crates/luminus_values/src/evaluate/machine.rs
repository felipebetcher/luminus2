//! The machine of evaluation: from a term and an environment to a value,
//! one loop over a stack of its own.
//!
//! An argument that is a call or a `match` is suspended and computed at
//! most once; a proof handed to a function that never looks at it is never
//! run. Any other argument is cheap and evaluated at once.
//!
//! **One value of a term.** A term in an environment has one value in a
//! check: its suspension (`Nodes::suspended`), made once for the
//! instance, the term and the environment, and forced once. An argument
//! is that suspension. A term a rule asks outside a run of the machine is
//! forced through it (`evaluate`), so the declared type of a mention, the
//! type of a binder that each rule reading it asks, and a body asked twice
//! are evaluated once and are one value, which every answer kept by value
//! serves. Inside a run the machine reads it where a part or a rule made
//! it, at a term whose value it reads at once, the subject of a
//! projection, the function of a call, the scrutinee of a `match`, and
//! makes none there (`held_or_entered`): a chain `s.f(1).f(1)...f(1)`
//! whose every level a rule typed is evaluated once, and not once a
//! level. A variable, a sort and a mention are their value wherever they
//! are read and are suspended nowhere; a member is one value under its
//! mention (`member`). A frame is given each value once (`Telescope`), so
//! an environment fixes its values. Lean's kernel keys what it found by
//! the expression, whose free variables are unique
//! (`src/kernel/type_checker.cpp`, `m_whnf_core`, `m_whnf`,
//! `m_infer_type`); Rocq types through a table of terms hash-consed in
//! their context (`kernel/hConstr.mli`, `typeops.ml`, `execute`) and
//! updates a cell once (`kernel/cClosure.ml`, `Zupdate`). Rocq keeps a
//! type only for a subterm that occurs twice, which a pass over the whole
//! term tells it; a rule here asks one term at a time, so each term asked
//! costs a suspension and an entry. Values are not hash-consed by their
//! shape: beta makes new values no table shares (smalltt, `README.md`,
//! On hash consing). A forced value is kept only where its forcing read
//! no refinement and not the position (`Region::keep_forced`); a step of
//! a neutral that read a refinement is kept in its cell until the
//! refinement ends (`Region::keep_step`). One whose head is an unknown is
//! that unknown, read through its solution as any value given before it
//! was solved. O(1) expected for each term asked,
//! and a suspension and an entry for each term a rule asks in an
//! environment, which go with the check, with a rollback, or, for what a
//! run made, at a collection.
//!
//! **The machine.** Evaluation is one loop over a stack of its own, in
//! the heap (`Pending`): what waits for a value is pushed, the term that
//! gives the value is entered, and the value is given to what waited.
//! The function of a call, the scrutinee of a `match`, the value of a
//! statement, a suspension that is forced, the solution of an unknown,
//! a definition or a binding that is opened and the neutral it is
//! opened under each wait there, so nothing of evaluation nests on the
//! stack of the thread: a chain of a million definitions, each waiting
//! on the one before, and a function that calls itself a million times
//! are a million entries of at most 40 bytes. Rocq's lazy machine has
//! the same shape (`kernel/cClosure.ml`: `knh` and `knr` loop over a
//! list of `Zapp`, `ZcaseT`, `Zproj` and `Zupdate`), and the update
//! frames are those of the STG machine (Peyton Jones, "Implementing
//! lazy functional languages on stock hardware", 1992).
//!
//! Time: O(1) for each step, and for a variable one step for each frame
//! between it and its binder; a collection costs what it keeps, and
//! runs once the run made four times what the last one kept. Space:
//! what is reachable from the stack of the machine and from the values
//! older than the run, and one entry of the stack for each value that
//! is waited for at one time. The bounds are the steps of the check
//! (`Limits::steps`) and its bytes (`Limits::space`), and no depth. A tuple written inside a tuple is the one thing evaluated by a
//! nested run of the machine, one level of the growing stack for each
//! level of the term (`argument`).
//!
//! tidy(tests_variant ValueForm): the crate of values, whose machine reads each kind of value it
//! computes

use crate::evaluate::state::State;
use crate::limits::{Shortcut, Wrong};
use crate::lists::Awaited;
use crate::nodes::tables::collect::Visitor;
use crate::value::ValueForm;
use crate::value::{
    Arguments, ClosureNode, Elimination, Environment, Flexible, Frame, Head, Instance, ListItems,
    LiteralNode, Neutral, ReadingStart, Region, RigidNode, Since, Suspended, Value,
};
use luminus_terms::TermBuilder;
use luminus_terms::Unknown;
use luminus_terms::{Form, Known, Primitive, Read, Term};

/// What the machine does next.
#[derive(Clone, Copy)]
pub(super) enum Control {
    /// Evaluates a term in an environment.
    Enter(ClosureNode),
    /// Gives a value to what waits for it, which may need it forced.
    Return(Value),
    /// Gives a value that is forced already to what waits for it.
    Deliver(Value),
    /// Opens the head of a neutral one step.
    Unfold(Neutral),
    /// The answer of `Unfold` for a neutral whose head does not open.
    Kept(Neutral),
}

/// What waits for a value: one level of the machine's stack. A level
/// that waits for a value which then waits itself becomes the
/// elimination of a neutral, and `Unfold` puts it back: the stack of an
/// evaluation that stopped is the spine of a neutral.
#[derive(Clone, Copy)]
pub(super) enum Pending {
    /// Eliminates the value: a call, a field, or a case of a sequence
    /// that stopped.
    Eliminate(Elimination),
    /// A sequence, `given` of whose names have their values, at the
    /// statement of a cursor, whose value this is, or a `match`, whose
    /// value takes it up. `reads` says the statement takes the value
    /// apart. Apart from `Eliminate` so that a case that reduces makes no
    /// closure in the region. A sequence with no names, and a `match`,
    /// have no frame.
    Statement {
        closure: ClosureNode,
        names: Option<Frame>,
        given: u32,
        cursor: u32,
        /// How many names the sequence has: its frame holds as many
        /// slots, which a collection keeps while they are filled.
        slots: u32,
        reads: bool,
    },
    /// Keeps the value in the cell of a suspension, where nothing read
    /// since `since` rests on a refinement or the position.
    Forced { suspended: Suspended, since: Since },
    /// Keeps the value in the cell of an unknown, as its solution there.
    Solved(Flexible),
    /// The value is what the neutral eliminates, with its head opened:
    /// the neutral's own elimination is run on it. It is kept in the
    /// neutral's cell where nothing read since `since` rests on a
    /// refinement.
    Opened { neutral: Neutral, since: Since },
    /// The value is the weak head of what the neutral eliminates: the
    /// neutral's own elimination is run on it, unless nothing opened.
    /// `start` is where the reading of the opening began.
    Weak {
        neutral: Neutral,
        start: ReadingStart,
    },
    /// Keeps the value as the answer of `Weak` for the neutral: in its
    /// cell where it is a value that is no neutral and nothing read
    /// since `start` rests on a refinement, and as an answer otherwise.
    Through {
        neutral: Neutral,
        start: ReadingStart,
    },
    /// Keeps the value in the cell of a neutral, as the neutral opened,
    /// where nothing read since `since` rests on a refinement.
    Unfolded { neutral: Neutral, since: Since },
    /// Opens the value until its head is none. `first` is the first
    /// neutral opened, and `since` is where the opening began: where it ends at a value that is no neutral, with
    /// nothing read that rests on a refinement, that value is the cell
    /// of the first neutral, and the steps between are kept nowhere.
    Opening {
        first: Option<Neutral>,
        since: Since,
    },
    /// The value is an argument of the call a neutral is, at a parameter
    /// its list names, opened: the call does not unfold where it is a
    /// piece that waits, and the measures from `measure` on are asked
    /// otherwise.
    Piece { neutral: Neutral, measure: u32 },
    /// The value is an operand of the call a neutral is, of a function
    /// the rules compute on closed numbers (`numbers.rs`), opened: it
    /// is kept in its slot of `opened`, and once the operands the
    /// function reads are there the call is computed, or opened by its
    /// definition where its equations say nothing of them. `position`
    /// is its place in the order the operands open in (`opened_at`),
    /// and where the first, the one the equations take apart, waits,
    /// the call is opened by its definition at once. `since` is where
    /// the first operand began to open.
    Operand {
        neutral: Neutral,
        opened: Arguments,
        position: OperandPlace,
        since: Since,
    },
    /// The count of a call of `replicate`, `take`, `drop` or `length`
    /// opened, or its items forced or stepped at `count` (`lists.rs`,
    /// `Awaited`): the call is read again at the value, by the count of a
    /// repeat or by its definition. `since` is where its opening began.
    ByCount {
        neutral: Neutral,
        since: Since,
        awaited: Awaited,
        count: Option<Value>,
    },
    /// Gives the value forced.
    Forcing,
}

const _: () = assert!(size_of::<Pending>() <= 40);

/// The place of an operand in the order the operands of a computed call
/// open in (`Pending::Operand`): a call computes on a few, so two bytes
/// hold it and the entry stays within its bytes.
#[derive(Clone, Copy)]
pub(super) struct OperandPlace(u16);

impl OperandPlace {
    pub(super) const FIRST: Self = Self(0);

    fn get(self) -> u32 {
        u32::from(self.0)
    }

    /// The next place, none past the last a call may have.
    fn next(self) -> Result<Self, Wrong> {
        self.0.checked_add(1).map(Self).ok_or(Wrong::malformed())
    }
}

/// How many copies of its item an array that repeats one holds, as
/// whoever asks for its value knows it (`State::array_at`).
pub enum Copies {
    /// The count as it stands, which the machine does not force.
    AsItStands,
    /// A closed number a rule that compares computed.
    Closed(Vec<u32>),
    /// A count that stays open, with the `replicate` the block states
    /// it read.
    Open { count: Value, replicate: Value },
}

/// How many times an array takes the one item it repeats: a closed
/// number of times, or a count that stays open.
enum Repeated {
    Closed(Vec<u32>),
    Open { count: Value, replicate: Value },
}

/// Whether evaluating a term makes a node: anything but a variable, a
/// mention and a sort, whose value is one wherever it is read.
fn makes_a_node(form: Form<'_, Unknown>) -> bool {
    !match form {
        Form::Variable(..) | Form::Mention(..) | Form::Sort(..) => true,
        Form::FunctionType { .. }
        | Form::Function { .. }
        | Form::Application { .. }
        | Form::Sequence { .. }
        | Form::Match(..)
        | Form::TupleType { .. }
        | Form::Tuple { .. }
        | Form::Projection { .. }
        | Form::Primitive { .. }
        | Form::Cast { .. }
        | Form::Decided { .. }
        | Form::Ap { .. }
        | Form::Number { .. }
        | Form::Offset { .. }
        | Form::List { .. }
        | Form::Unknown { .. } => false,
    }
}

impl Control {
    /// Shows each value the control holds.
    fn each(&mut self, visitor: &mut dyn Visitor) {
        match self {
            Self::Enter(closure) => closure.each(visitor),
            Self::Return(value) | Self::Deliver(value) => visitor.value(value),
            Self::Unfold(neutral) | Self::Kept(neutral) => visitor.neutral(neutral),
        }
    }
}

impl Pending {
    /// Shows each value the level holds.
    fn each(&mut self, visitor: &mut dyn Visitor) {
        match self {
            Self::Eliminate(elimination) => elimination.each(visitor),
            Self::Statement {
                closure,
                names,
                slots,
                ..
            } => {
                closure.each(visitor);
                if let Some(names) = names {
                    visitor.names(names, *slots);
                }
            }
            Self::Forced { suspended, .. } => visitor.suspended(suspended),
            Self::Solved(flexible) => visitor.flexible(flexible),
            Self::Opened { neutral, .. }
            | Self::Unfolded { neutral, .. }
            | Self::Weak { neutral, .. }
            | Self::Through { neutral, .. }
            | Self::Piece { neutral, .. } => visitor.neutral(neutral),
            Self::Opening { first, .. } => {
                if let Some(first) = first {
                    visitor.neutral(first);
                }
            }
            Self::Operand {
                neutral, opened, ..
            } => {
                visitor.neutral(neutral);
                visitor.arguments(opened);
            }
            Self::ByCount { neutral, count, .. } => {
                visitor.neutral(neutral);
                if let Some(count) = count {
                    visitor.value(count);
                }
            }
            Self::Forcing => {}
        }
    }

    /// Whether it reads the value it waits for, which is then forced.
    fn reads(&self) -> bool {
        match self {
            Self::Eliminate(_) | Self::Opening { .. } | Self::Forcing => true,
            Self::Statement { reads, .. } => *reads,
            Self::Forced { .. }
            | Self::Solved(_)
            | Self::Opened { .. }
            | Self::Weak { .. }
            | Self::Through { .. }
            | Self::Unfolded { .. }
            | Self::Piece { .. }
            | Self::Operand { .. }
            | Self::ByCount { .. } => false,
        }
    }
}

impl<'s> State<'s> {
    pub fn evaluate(
        &mut self,
        work: &TermBuilder<'s>,
        instance: Instance,
        term: Term,
        environment: Environment,
    ) -> Result<Value, Wrong> {
        let closure = ClosureNode {
            instance,
            term,
            environment,
        };
        // A rule that asks a term outside a run reads its one value, as
        // an argument is read: forced once, and given back from its cell
        // after (`Nodes::suspended`).
        if self.running
            || !self.takes(Shortcut::Values)
            || !makes_a_node(self.form(work, instance, term))
        {
            return self.machine(work, None, Control::Enter(closure));
        }
        let suspended = self.suspension(closure);
        let node = self.region[suspended];
        // A value whose head is an unknown is that unknown, which reads
        // its solution wherever a rule reads the head (`forced`,
        // `force`), as a value a frame was given before the unknown was
        // solved does: the value forced before a solution is the value
        // after it.
        if let Some(forced) = node.forced {
            return Ok(forced);
        }
        let forced = Pending::Forced {
            suspended,
            since: self.region.since(),
        };
        self.machine(work, Some(forced), Control::Enter(closure))
    }

    /// The one suspension of a term in an environment, made where there
    /// is none. O(1) expected.
    fn suspension(&mut self, closure: ClosureNode) -> Suspended {
        self.region.nodes.suspension(closure)
    }

    /// A term that stands where its value is read at once, the subject
    /// of a projection, the function of a call, the scrutinee of a
    /// `match`: the suspension that a part or a rule made of it in the
    /// same environment, where there is one, and otherwise the term to
    /// enter. A chain `s.f(1).f(1)...` whose every level a rule typed is
    /// so evaluated once, not once a level. Nothing is made here, so a
    /// run costs one lookup for such a term and holds nothing more.
    pub(super) fn held_or_entered(
        &mut self,
        work: &TermBuilder<'s>,
        closure: ClosureNode,
    ) -> Control {
        if self.takes(Shortcut::Values)
            && makes_a_node(self.form(work, closure.instance, closure.term))
            && let Some(suspended) = self.region.nodes.kept_suspension(closure)
        {
            return Control::Return(Value::suspended(suspended));
        }
        Control::Enter(closure)
    }

    /// Runs the machine from one control until what it pushed is gone,
    /// `first` being pushed before anything. What it refuses leaves the
    /// stack as it found it.
    pub(super) fn machine(
        &mut self,
        work: &TermBuilder<'s>,
        first: Option<Pending>,
        control: Control,
    ) -> Result<Value, Wrong> {
        let base = self.pending.len();
        let outermost = !self.running;
        if outermost {
            self.running = true;
            let region = &mut self.region;
            region.collection.run_begins(
                &region.nodes,
                &region.answers,
                &region.cells,
                &region.readings,
            );
            self.alive = 0;
            self.dropped = 0;
        }
        self.pending.extend(first);
        let mut result = self.turns(work, base, outermost, control);
        if result.is_err() {
            self.pending.truncate(base);
        }
        if outermost {
            self.running = false;
            // What the run made decides, and not what it still holds:
            // what is left for the checks after it is then the same
            // however often it collected on the way.
            if let Ok(value) = &mut result
                && self.region.collection.young_nodes(&self.region.nodes) + self.dropped
                    > self.bounds.after
            {
                let mut control = Control::Deliver(*value);
                self.collect(&mut control);
                if let Control::Deliver(moved) = control {
                    *value = moved;
                }
            }
            self.region.collection.run_ends();
        }
        result
    }

    /// Drops what the run in work made and nothing reaches
    /// (`collect.rs`). The control and the stack of the machine are all
    /// a run holds between two turns.
    fn collect(&mut self, control: &mut Control) {
        let mut pending = std::mem::take(&mut self.pending);
        let made = self.region.collection.young_nodes(&self.region.nodes);
        let Region {
            nodes,
            answers,
            cells,
            readings,
            collection,
            ..
        } = &mut self.region;
        collection.collect(nodes, answers, cells, readings, &mut |visitor| {
            control.each(visitor);
            for waiting in &mut pending {
                waiting.each(visitor);
            }
        });
        self.pending = pending;
        self.alive = self.region.collection.young_nodes(&self.region.nodes);
        self.dropped += made - self.alive;
    }

    /// The bytes the check holds in its region and on the stack of the
    /// machine.
    fn held(&self) -> usize {
        self.region.bytes() + self.pending.len() * size_of::<Pending>()
    }

    /// At the head of a turn of the outermost run: collects where the
    /// young part grew past what the last collection left, and refuses
    /// where the check holds more than its bound after a collection.
    /// The bound is asked at turns that do not depend on when a
    /// collection runs, and always after one, so what is refused does
    /// not depend on it either.
    fn collect_at(&mut self, turn: u32, control: &mut Control) -> Result<(), Wrong> {
        // tidy(constant): tuning: how often the bound of space is asked, which refuses the same at
        // any spacing since it is asked again after each collection
        const EVERY: u32 = 256;
        let over = turn.is_multiple_of(EVERY) && self.held() > self.bounds.space();
        let due = self.bounds.during == 0
            || (turn.is_multiple_of(EVERY)
                && self.region.collection.young_nodes(&self.region.nodes)
                    >= self.bounds.during.max(4 * self.alive));
        if over || due {
            self.collect(control);
        }
        if over && self.held() > self.bounds.space() {
            return Err(Wrong::Bound(crate::limits::Budget::Space));
        }
        Ok(())
    }

    /// The loop of the machine. A neutral whose head does not open is
    /// its own answer.
    fn turns(
        &mut self,
        work: &TermBuilder<'s>,
        base: usize,
        outermost: bool,
        mut control: Control,
    ) -> Result<Value, Wrong> {
        let mut turn = 0u32;
        loop {
            // A value moves only here, where no turn is in work, and
            // only in the outermost run: a nested one is inside a turn.
            if outermost {
                turn = turn.wrapping_add(1);
                self.collect_at(turn, &mut control)?;
            }
            control = match control {
                Control::Enter(closure) => self.enter(work, closure)?,
                Control::Unfold(neutral) => {
                    let since = self.region.since();
                    self.unfold(work, neutral, 0, true, since)?
                }
                Control::Return(value) => match self.pending.last() {
                    Some(top) if self.pending.len() > base && top.reads() => {
                        self.forced(work, value)?
                    }
                    _ => Control::Deliver(value),
                },
                Control::Deliver(value) => {
                    if self.pending.len() == base {
                        return Ok(value);
                    }
                    let top = self.pending.pop().ok_or(Wrong::malformed())?;
                    self.resume(work, top, value)?
                }
                Control::Kept(neutral) => {
                    if self.pending.len() == base {
                        return Ok(Value::neutral(neutral));
                    }
                    match self.pending.pop().ok_or(Wrong::malformed())? {
                        Pending::Opened { neutral: outer, .. } => Control::Kept(outer),
                        Pending::Opening { .. } => Control::Deliver(Value::neutral(neutral)),
                        top @ (Pending::Eliminate(_)
                        | Pending::Statement { .. }
                        | Pending::Forced { .. }
                        | Pending::Solved(_)
                        | Pending::Weak { .. }
                        | Pending::Through { .. }
                        | Pending::Unfolded { .. }
                        | Pending::Piece { .. }
                        | Pending::Operand { .. }
                        | Pending::ByCount { .. }
                        | Pending::Forcing) => self.resume(work, top, Value::neutral(neutral))?,
                    }
                }
            };
        }
    }

    /// One step of a term: its value, or what it waits for pushed and
    /// the term to go on with.
    fn enter(&mut self, work: &TermBuilder<'s>, closure: ClosureNode) -> Result<Control, Wrong> {
        self.step()?;
        let ClosureNode {
            instance,
            term,
            environment,
        } = closure;
        let inside = |term| ClosureNode {
            instance,
            term,
            environment,
        };
        let value = match self.form(work, instance, term) {
            Form::Variable(index) => self.lookup(environment, index)?,
            Form::Mention(target, site) => self.mention(work, instance, target, site)?,
            Form::Sort(class, site) => Value::sort_at(
                class,
                match site {
                    Some(site) => self.sort_level(work, instance, site)?,
                    None => crate::levels::Found::LOWEST,
                },
            ),
            Form::FunctionType { .. } => Value::function_type(self.region.nodes.closure(closure)),
            Form::Function { .. } => Value::function(self.region.nodes.closure(closure)),
            Form::TupleType { .. } => Value::tuple_type(self.region.nodes.closure(closure)),
            Form::Tuple { fields } => {
                let given = self.region.nodes.reserve(fields.len());
                for (position, field) in fields.iter().enumerate() {
                    let value = self.argument(work, instance, field, environment)?;
                    self.region.give(given, position as u32, value);
                }
                self.region.nodes.tuple(given)
            }
            Form::Projection { value, field } => {
                self.pending
                    .push(Pending::Eliminate(Elimination::Project(field)));
                return Ok(self.held_or_entered(work, inside(value.term())));
            }
            Form::Primitive { type_, primitive } => match primitive {
                Primitive::FieldAddress {
                    constructor,
                    field,
                    address,
                } => {
                    let type_ = self.region.nodes.closure(inside(type_));
                    let at = crate::value::FieldAt { constructor, field };
                    self.pending.push(Pending::Eliminate(Elimination::Address(
                        type_,
                        crate::value::Addressed::Field(at),
                    )));
                    return Ok(Control::Enter(inside(address.term())));
                }
                // The value in a cell read for its tag is the value.
                Primitive::Tag { value, .. } => return Ok(Control::Enter(inside(value.term()))),
                // The view of an address keeps its type and its values.
                Primitive::View { address, values } => {
                    let type_ = self.region.nodes.closure(inside(type_));
                    let given = self.region.nodes.reserve(values.len());
                    for (position, value) in values.iter().enumerate() {
                        let value = self.argument(work, instance, value.term(), environment)?;
                        self.region.give(given, position as u32, value);
                    }
                    self.pending.push(Pending::Eliminate(Elimination::Address(
                        type_,
                        crate::value::Addressed::View(given),
                    )));
                    return Ok(Control::Enter(inside(address.term())));
                }
                Primitive::Array { .. } | Primitive::RepeatedArray { .. } => {
                    self.array_at(work, closure, Copies::AsItStands)?
                }
                // A list of cells seen as an array is that list, where a
                // rule that compares opens it: a cast from the array type
                // to itself, which keeps how it was written.
                Primitive::Sized {
                    cells,
                    proof,
                    statement,
                } => {
                    let type_ = self.argument(work, instance, type_, environment)?;
                    let node = crate::value::CastNode {
                        from: type_,
                        to: type_,
                        value: self.argument(work, instance, cells.term(), environment)?,
                        proof: Some(crate::value::CastProof::Given(self.argument(
                            work,
                            instance,
                            proof,
                            environment,
                        )?)),
                        seen: Some(crate::value::Seen::Sized(self.argument(
                            work,
                            instance,
                            statement.term(),
                            environment,
                        )?)),
                    };
                    self.region.nodes.cast(node)
                }
                // A move of tokens nothing opens.
                Primitive::Cut { .. }
                | Primitive::CutThrough { .. }
                | Primitive::Mend { .. }
                | Primitive::MendThrough { .. }
                | Primitive::Viewed { .. } => {
                    let closure = self.region.nodes.closure(inside(term));
                    self.region
                        .nodes
                        .neutral(Head::Unopened(closure), None, None)
                }
            },
            Form::Sequence { statements, result } => {
                let frame = self.names(environment, statements.slots());
                let sequence = (closure, statements, result);
                return self.sequence_from(work, sequence, frame, 0, None, None);
            }
            // The value a `match` takes apart is read at once, and the
            // `match` is taken up with it.
            Form::Match(case) => {
                self.pending.push(Pending::Statement {
                    closure,
                    names: None,
                    given: 0,
                    cursor: 0,
                    slots: 0,
                    reads: true,
                });
                return Ok(self.held_or_entered(
                    work,
                    ClosureNode {
                        term: case.scrutinee.term(),
                        ..closure
                    },
                ));
            }
            Form::Number {
                type_,
                negative,
                magnitude,
            } => {
                let magnitude = self.magnitude(magnitude)?;
                // A number whose type is the `Natural` itself is of it;
                // any other is an integer of a fixed type, which its
                // rule checked.
                let natural = match self.form(work, instance, type_).mention() {
                    Some((target, site)) => {
                        let global = self.resolve(work, instance, target);
                        (self.known(work, global) == Some(Known::Natural)).then_some((target, site))
                    }
                    None => None,
                };
                match natural {
                    Some((target, site)) => {
                        let ValueForm::Rigid(of) =
                            self.mention(work, instance, target, site)?.as_it_stands()
                        else {
                            return Err(Wrong::malformed());
                        };
                        self.region
                            .nodes
                            .literal(LiteralNode::Natural { of, magnitude })
                    }
                    None => {
                        let of = self.argument(work, instance, type_, environment)?;
                        self.region.nodes.literal(LiteralNode::Word {
                            of,
                            negative,
                            magnitude,
                        })
                    }
                }
            }
            Form::Offset { type_, by, rest } => {
                let Some((target, site)) = self.form(work, instance, type_).mention() else {
                    return Err(Wrong::malformed());
                };
                let global = self.resolve(work, instance, target);
                if self.known(work, global) != Some(Known::Natural) {
                    return Err(Wrong::malformed());
                }
                let ValueForm::Rigid(of) =
                    self.mention(work, instance, target, site)?.as_it_stands()
                else {
                    return Err(Wrong::malformed());
                };
                let by = self.magnitude(by)?;
                let rest = self.argument(work, instance, rest, environment)?;
                self.region
                    .nodes
                    .literal(LiteralNode::Offset { of, by, rest })
            }
            Form::List { type_, items } => {
                let of = self
                    .written_known(work, instance, type_, environment, Known::List)?
                    .0;
                let given = self.region.nodes.reserve(items.len());
                for (position, item) in items.iter().enumerate() {
                    let value = self.argument(work, instance, item, environment)?;
                    self.region.give(given, position as u32, value);
                }
                self.region.nodes.literal(LiteralNode::List {
                    of,
                    items: ListItems::Each(given),
                })
            }
            Form::Cast {
                from,
                to,
                proof,
                value,
            } => {
                let node = crate::value::CastNode {
                    from: self.argument(work, instance, from, environment)?,
                    to: self.argument(work, instance, to, environment)?,
                    value: self.argument(work, instance, value, environment)?,
                    proof: Some(crate::value::CastProof::Given(self.argument(
                        work,
                        instance,
                        proof.term(),
                        environment,
                    )?)),
                    seen: None,
                };
                self.region.nodes.cast(node)
            }
            // A proof nothing opens.
            Form::Decided { .. } => {
                let closure = self.region.nodes.closure(inside(term));
                self.region
                    .nodes
                    .neutral(Head::Decided(closure), None, None)
            }
            Form::Ap {
                family,
                left,
                right,
                proof,
            } => {
                let node = crate::value::ApNode {
                    family: self.argument(work, instance, family.term(), environment)?,
                    left: self.argument(work, instance, left, environment)?,
                    right: self.argument(work, instance, right, environment)?,
                    proof: self.argument(work, instance, proof.term(), environment)?,
                };
                self.region.nodes.ap(node)
            }
            Form::Unknown { unknown, under } => {
                let environment = self.outside(environment, under)?;
                match work.solution(unknown) {
                    Some(solution) => {
                        return Ok(Control::Enter(ClosureNode {
                            instance,
                            term: solution,
                            environment,
                        }));
                    }
                    None => Value::unknown(self.region.nodes.flexible(unknown, environment)),
                }
            }
            Form::Application {
                function,
                arguments,
            } => {
                let given = self.region.nodes.reserve(arguments.len());
                for (position, argument) in arguments.iter().enumerate() {
                    let value = self.argument(work, instance, argument, environment)?;
                    self.region.give(given, position as u32, value);
                }
                self.pending
                    .push(Pending::Eliminate(Elimination::Apply(given)));
                return Ok(self.held_or_entered(work, inside(function.term())));
            }
        };
        Ok(Control::Return(value))
    }

    /// The list of a list of cells seen as an array, alone, with nothing
    /// that eliminates it; none for any other value.
    pub fn sized_cells(&self, value: Value) -> Option<Value> {
        let neutral = value.as_it_stands().neutral()?;
        let node = self.region[neutral];
        let (Some(cast), None, None) = (node.head.cast(), node.of, node.elimination) else {
            return None;
        };
        let cast = self.region[cast];
        cast.seen.map(|_| cast.value)
    }

    /// One step of forcing a value that what waits on top reads: the
    /// value where nothing of it is suspended, or what computes it.
    fn forced(&mut self, work: &TermBuilder<'s>, value: Value) -> Result<Control, Wrong> {
        Ok(match value.as_it_stands() {
            ValueForm::Suspended(suspended) => {
                let node = self.region[suspended];
                match node.forced {
                    Some(forced) => Control::Return(forced),
                    None => {
                        self.pending.push(Pending::Forced {
                            suspended,
                            since: self.region.since(),
                        });
                        Control::Enter(node.closure)
                    }
                }
            }
            ValueForm::Unknown(flexible) => match self.solving(work, flexible) {
                Some(control) => control,
                None => Control::Deliver(value),
            },
            ValueForm::Neutral(neutral) if self.region[neutral].head.unknown().is_some() => {
                Control::Unfold(neutral)
            }
            ValueForm::Sort(..)
            | ValueForm::FunctionType(_)
            | ValueForm::Function(_)
            | ValueForm::Rigid(_)
            | ValueForm::Constructed(_)
            | ValueForm::TupleType(_)
            | ValueForm::Tuple(_)
            | ValueForm::Local(_)
            | ValueForm::Neutral(_)
            | ValueForm::Over(_)
            | ValueForm::Literal(_) => Control::Deliver(value),
        })
    }

    /// The value of the solution of an unknown in its environment, kept
    /// once computed; none while it is not solved.
    pub(super) fn solving(
        &mut self,
        work: &TermBuilder<'s>,
        flexible: Flexible,
    ) -> Option<Control> {
        let node = self.region[flexible];
        if let Some(solved) = node.solved {
            return Some(Control::Return(solved));
        }
        let solution = work.solution(node.unknown)?;
        self.pending.push(Pending::Solved(flexible));
        Some(Control::Enter(ClosureNode {
            instance: self.root,
            term: solution,
            environment: node.environment,
        }))
    }

    /// Gives a value to what waited for it.
    fn resume(
        &mut self,
        work: &TermBuilder<'s>,
        waiting: Pending,
        value: Value,
    ) -> Result<Control, Wrong> {
        // A list seen as an array is that list to whatever takes it
        // apart: nothing compares to open it.
        if matches!(waiting, Pending::Eliminate(_) | Pending::Statement { .. })
            && let Some(cells) = self.sized_cells(value)
        {
            self.pending.push(waiting);
            return Ok(Control::Return(cells));
        }
        Ok(match waiting {
            Pending::Eliminate(Elimination::Apply(arguments)) => {
                self.apply(work, value, arguments)?
            }
            Pending::Eliminate(Elimination::Project(field)) => {
                Control::Return(self.field(work, value, field)?)
            }
            // The address of a field or a view is the address it is of
            // and a step: nothing opens it.
            Pending::Eliminate(elimination @ Elimination::Address(..)) => {
                Control::Return(self.eliminated(value, elimination)?)
            }
            Pending::Eliminate(Elimination::Case(stopped, cursor)) => {
                self.sequence_taken_up(work, stopped, cursor, value)?
            }
            Pending::Statement {
                closure,
                names,
                given,
                cursor,
                ..
            } => {
                let form = self.form(work, closure.instance, closure.term);
                if let Some(case) = form.case() {
                    self.match_taken(work, closure, case, value)?
                } else {
                    let Some((statements, result)) = form.sequence() else {
                        return Err(Wrong::malformed());
                    };
                    let sequence = (closure, statements, result);
                    let taken = Some(value);
                    self.sequence_from(work, sequence, names, given, Some(cursor), taken)?
                }
            }
            Pending::Forced { suspended, since } => {
                self.region.keep_forced(suspended, value, since);
                Control::Return(value)
            }
            Pending::Solved(flexible) => {
                self.region.solve(flexible, value);
                Control::Return(value)
            }
            Pending::Opened { neutral, since } => self.opened(neutral, value, since),
            Pending::Weak { neutral, start } => {
                let node = self.region[neutral];
                match node.elimination {
                    Some(elimination) if node.of.map(Value::neutral) != Some(value) => {
                        self.pending.push(Pending::Through { neutral, start });
                        self.pending.push(Pending::Eliminate(elimination));
                        Control::Deliver(value)
                    }
                    // Nothing of what it eliminates opened: it waits,
                    // while what it read holds.
                    _ => {
                        self.keep_waiting(work, neutral, start, false);
                        Control::Kept(neutral)
                    }
                }
            }
            Pending::Through { neutral, start } => {
                if !self.region.keep_read_weak_head(neutral, value, start) {
                    let reads = self.reads_since(work, start);
                    self.region.answers.keep_through(neutral, value, reads);
                }
                Control::Return(value)
            }
            Pending::Unfolded { neutral, since } => {
                self.region.keep_step(neutral, value, since);
                Control::Return(value)
            }
            Pending::Opening { first, since } => match value.blocking() {
                // A definition alone that a call waits on is called as it
                // is: its call goes through its list (`unfold`).
                crate::value::Blocking::OnAVariable(crate::value::StuckOn::Neutral(neutral))
                    if self.called_alone(neutral) =>
                {
                    Control::Deliver(value)
                }
                crate::value::Blocking::OnAVariable(crate::value::StuckOn::Neutral(neutral)) => {
                    self.step()?;
                    let first = first.or(Some(neutral));
                    self.pending.push(Pending::Opening { first, since });
                    self.towards_weak_head(work, neutral)
                }
                crate::value::Blocking::OnAVariable(crate::value::StuckOn::Local(local)) => {
                    match self.opened_local(local) {
                        Some(opened) => {
                            self.step()?;
                            self.pending.push(Pending::Opening { first, since });
                            Control::Return(opened)
                        }
                        None => Control::Deliver(value),
                    }
                }
                crate::value::Blocking::Whole
                | crate::value::Blocking::OnAnUnknown
                | crate::value::Blocking::Suspended => {
                    if let Some(first) = first {
                        self.region.keep_weak_head(first, value, since);
                    }
                    Control::Deliver(value)
                }
            },
            Pending::Piece { neutral, measure } => {
                // An argument that waits on an unknown is no piece yet,
                // and may become one: the call waits on the unknown, so
                // what it comes to does not follow when it was solved.
                let unknown = self.flexible(value);
                if let Some(unknown) = unknown {
                    self.region.readings.met(unknown);
                }
                let waits = self.region.piece_of(value).is_some() || unknown.is_some();
                match (waits, value.blocking()) {
                    (true, _) => Control::Kept(neutral),
                    // An argument that waits on a variable is no piece
                    // here, and may be one where a refinement gives the
                    // variable a value: the step goes past the variable,
                    // which is what it reads from where it begins.
                    (false, crate::value::Blocking::OnAVariable(_)) => {
                        let since = self.region.since();
                        self.region.readings.passed_a_variable();
                        self.unfold(work, neutral, measure, false, since)?
                    }
                    (
                        false,
                        crate::value::Blocking::Whole
                        | crate::value::Blocking::OnAnUnknown
                        | crate::value::Blocking::Suspended,
                    ) => self.unfold(work, neutral, measure, false, self.region.since())?,
                }
            }
            Pending::Operand {
                neutral,
                opened,
                position: place,
                since,
            } => {
                let position = place.get();
                let call = self
                    .computed_call(work, neutral)
                    .ok_or(Wrong::malformed())?;
                // A number more than a value is opened through the
                // value too, so an operand is one closed part over what
                // is no number, however it was written.
                let at = Self::opened_at(&call, position);
                let written = self.operand(&call, at)?;
                let slots = Self::operand_at(&call, opened, at);
                if let Some(under) = self.operand_opened(work, slots, written, value)? {
                    self.pending.push(Pending::Operand {
                        neutral,
                        opened,
                        position: place,
                        since,
                    });
                    self.pending.push(self.opening());
                    return Ok(Control::Return(under));
                }
                // Where the operand the equations take apart waits, the
                // call waits on it: nothing else of it is opened.
                if position == 0 && self.waits_on_taken_apart(work, &call, opened) {
                    self.unfold(work, neutral, 0, false, self.region.since())?
                } else if position + 1 < Self::operands_read(&call) {
                    self.pending.push(Pending::Operand {
                        neutral,
                        opened,
                        position: place.next()?,
                        since,
                    });
                    self.pending.push(self.opening());
                    Control::Return(self.operand(&call, Self::opened_at(&call, position + 1))?)
                } else {
                    match self.operate(work, &call, opened)? {
                        Some(computed) => {
                            self.step()?;
                            self.region.keep_step(neutral, computed, since);
                            Control::Return(computed)
                        }
                        // Where the equations would take a closed operand
                        // a unit at a time, each unit waiting on another,
                        // the call waits whole (`waits_past_a_unit`).
                        None if self.waits_past_a_unit(work, &call, opened) => {
                            Control::Kept(neutral)
                        }
                        None => self.unfold(work, neutral, 0, false, self.region.since())?,
                    }
                }
            }
            // The call is read again at what it waited for, and opened by
            // its definition where that reads nothing.
            Pending::ByCount {
                neutral,
                since,
                awaited,
                count,
            } => match self.by_count(work, neutral, since, (awaited, count), Some(value))? {
                Some(control) => control,
                None => self.unfold(work, neutral, 0, false, since)?,
            },
            Pending::Forcing => Control::Deliver(value),
        })
    }

    /// A type written out as a known former applied, as a literal
    /// states its type: the former as a value at its arguments, and the
    /// terms of the arguments. `Malformed` for any other term.
    fn written_known(
        &mut self,
        work: &TermBuilder<'s>,
        instance: Instance,
        type_: Term,
        environment: Environment,
        known: Known,
    ) -> Result<(crate::value::Rigid, Vec<Term>), Wrong> {
        let Some((function, arguments)) = self.form(work, instance, type_).application() else {
            return Err(Wrong::malformed());
        };
        let Some((target, site)) = self.form(work, instance, function.term()).mention() else {
            return Err(Wrong::malformed());
        };
        let global = self.resolve(work, instance, target);
        if self.known(work, global) != Some(known) {
            return Err(Wrong::malformed());
        }
        let terms: Vec<Term> = arguments.iter().collect();
        let parameters = self.region.nodes.reserve(terms.len());
        for (position, argument) in terms.iter().enumerate() {
            let value = self.argument(work, instance, *argument, environment)?;
            self.region.give(parameters, position as u32, value);
        }
        let mention = self.mention_of(work, instance, target, site)?;
        let of = self.region.nodes.rigid_node(RigidNode {
            mention,
            arguments: Some(parameters),
        });
        Ok((of, terms))
    }

    /// The value of an array where code runs (`Primitive::Array`, the
    /// closure of its term): the list of `.Initialized` of each item, seen
    /// as the array as `Primitive::Sized` is, so that it is written back at its type.
    /// One item repeated is one literal of the list, taken as many times
    /// as the count of its type says: the number a rule that compares
    /// computed (`Copies::Closed`, `spine.rs`), and the count as it stands
    /// otherwise, which the machine does not force (in a copy a key is its
    /// value). One that is no closed number gives a value nothing opens,
    /// the term kept, which a rule that compares takes up again
    /// (`operands.rs`, `repeated_step`): to the literal where the count
    /// computes to a number, and to the call of `replicate` the block
    /// states it read where it stays open (`Copies::Open`), which is the
    /// list an array that repeats its item where nothing runs is.
    pub fn array_at(
        &mut self,
        work: &TermBuilder<'s>,
        closure: ClosureNode,
        copies: Copies,
    ) -> Result<Value, Wrong> {
        let ClosureNode {
            instance,
            term,
            environment,
        } = closure;
        let (type_, cells, written): (Term, Term, Result<Vec<Term>, Term>) =
            match self.form(work, instance, term) {
                Form::Primitive {
                    type_,
                    primitive: Primitive::Array { cells_type, items },
                } => (type_, cells_type, Ok(items.iter().collect())),
                Form::Primitive {
                    type_,
                    primitive: Primitive::RepeatedArray { cells_type, item },
                } => (type_, cells_type, Err(item)),
                Form::Variable(_)
                | Form::Mention(..)
                | Form::Sort(..)
                | Form::FunctionType { .. }
                | Form::Function { .. }
                | Form::Application { .. }
                | Form::Sequence { .. }
                | Form::Match(..)
                | Form::TupleType { .. }
                | Form::Tuple { .. }
                | Form::Projection { .. }
                | Form::Primitive { .. }
                | Form::Cast { .. }
                | Form::Decided { .. }
                | Form::Ap { .. }
                | Form::Number { .. }
                | Form::Offset { .. }
                | Form::List { .. }
                | Form::Unknown { .. } => return Err(Wrong::malformed()),
            };
        let (of, content) = self.written_known(work, instance, cells, environment, Known::List)?;
        let [content] = content[..] else {
            return Err(Wrong::malformed());
        };
        let (content, held) =
            self.written_known(work, instance, content, environment, Known::Content)?;
        let [held] = held[..] else {
            return Err(Wrong::malformed());
        };
        let held = self.argument(work, instance, held, environment)?;
        let initialized = self
            .constructor_mention(
                work,
                self.region[content].mention,
                crate::enumerations::ContentForm::Initialized.number(),
            )
            .ok_or(Wrong::malformed())?;
        // The cell of an item: `.Initialized` of its value.
        let cell = |state: &mut Self, item: Term| -> Result<Value, Wrong> {
            let value = state.argument(work, instance, item, environment)?;
            let fields = state.run_of(&[held, value]);
            state.member_at(work, RigidNode::new(initialized, Some(fields)))
        };
        let item = match written {
            Ok(items) => {
                let given = self.region.nodes.reserve(items.len());
                for (position, item) in items.iter().enumerate() {
                    let cell = cell(self, *item)?;
                    self.region.give(given, position as u32, cell);
                }
                let items = ListItems::Each(given);
                let list = self.region.nodes.literal(LiteralNode::List { of, items });
                return self.array_seen(work, (instance, type_, environment), list);
            }
            Err(item) => item,
        };
        let count = match copies {
            Copies::Closed(count) => Repeated::Closed(count),
            Copies::Open { count, replicate } => Repeated::Open { count, replicate },
            Copies::AsItStands => {
                let count = self
                    .repeated_count(work, closure)?
                    .ok_or(Wrong::malformed())?;
                let layer = self.layer(work, count);
                if layer.of.is_none() || layer.rest.is_some() {
                    let closure = self.region.nodes.closure(closure);
                    return Ok(self
                        .region
                        .nodes
                        .neutral(Head::Unopened(closure), None, None));
                }
                Repeated::Closed(layer.closed)
            }
        };
        let cell = cell(self, item)?;
        let list = match count {
            Repeated::Open { count, replicate } => {
                // The call of a definition, which no step of the machine
                // opens here: a neutral, as evaluation makes one.
                let arguments = self.run_of(&[Value::rigid(content), count, cell]);
                self.eliminated(replicate, Elimination::Apply(arguments))?
            }
            Repeated::Closed(magnitude) if magnitude.is_empty() => {
                self.region.nodes.literal(LiteralNode::List {
                    of,
                    items: ListItems::Each(Arguments::NONE),
                })
            }
            Repeated::Closed(magnitude) => {
                let count = self.magnitude(&magnitude)?;
                let items = ListItems::Repeated { item: cell, count };
                self.region.nodes.literal(LiteralNode::List { of, items })
            }
        };
        self.array_seen(work, (instance, type_, environment), list)
    }

    /// A list of cells seen as the array of its type, written at
    /// `type_`, so that it is written back at its type.
    fn array_seen(
        &mut self,
        work: &TermBuilder<'s>,
        (instance, type_, environment): (Instance, Term, Environment),
        list: Value,
    ) -> Result<Value, Wrong> {
        let type_ = self.argument(work, instance, type_, environment)?;
        Ok(self.region.nodes.cast(crate::value::CastNode {
            from: type_,
            to: type_,
            value: list,
            proof: None,
            seen: Some(crate::value::Seen::Array),
        }))
    }

    /// The count of an array that repeats one item, the second argument of
    /// its type, as it stands: a binding is read through, and nothing is
    /// forced. None for an array of items each written.
    pub fn repeated_count(
        &mut self,
        work: &TermBuilder<'s>,
        closure: ClosureNode,
    ) -> Result<Option<Value>, Wrong> {
        let ClosureNode {
            instance,
            term,
            environment,
        } = closure;
        let Some((type_, Primitive::RepeatedArray { .. })) =
            self.form(work, instance, term).primitive()
        else {
            return Ok(None);
        };
        let Some((_, arguments)) = self.form(work, instance, type_).application() else {
            return Err(Wrong::malformed());
        };
        let Some(count) = arguments.iter().nth(1) else {
            return Err(Wrong::malformed());
        };
        let mut count = self.argument(work, instance, count, environment)?;
        while let Some(local) = count.as_it_stands().local()
            && let Some(value) = self.opened_local(local)
        {
            count = value;
        }
        Ok(Some(count))
    }

    /// The value of a term that stands as an argument.
    pub fn argument(
        &mut self,
        work: &TermBuilder<'s>,
        instance: Instance,
        term: Term,
        environment: Environment,
    ) -> Result<Value, Wrong> {
        match self.form(work, instance, term) {
            Form::Application { .. }
            | Form::Projection { .. }
            | Form::Primitive {
                primitive:
                    Primitive::FieldAddress { .. }
                    | Primitive::View { .. }
                    | Primitive::Cut { .. }
                    | Primitive::CutThrough { .. }
                    | Primitive::Mend { .. }
                    | Primitive::MendThrough { .. }
                    | Primitive::Viewed { .. },
                ..
            }
            | Form::Cast { .. }
            | Form::Ap { .. }
            | Form::Sequence { .. }
            | Form::Match(..) => {
                let closure = ClosureNode {
                    instance,
                    term,
                    environment,
                };
                Ok(Value::suspended(self.suspension(closure)))
            }
            // A list of cells seen as an array is its node at once: a
            // suspension forced towards a weak head would keep the list
            // the node opens to, which is of another type.
            // A tuple and a list hold their parts as arguments, a number
            // more than a value its rest, and an unknown its solution: each
            // comes back here for what it holds, so one written inside
            // another nests, as the term does. Every argument evaluated
            // goes through the guard, which costs a comparison where the
            // stack has room.
            Form::Variable(_)
            | Form::Mention(..)
            | Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::Function { .. }
            | Form::TupleType { .. }
            | Form::Tuple { .. }
            | Form::Primitive { .. }
            | Form::Decided { .. }
            | Form::Number { .. }
            | Form::Offset { .. }
            | Form::List { .. }
            | Form::Unknown { .. } => {
                self.nested(|state| state.evaluate(work, instance, term, environment))
            }
        }
    }
}

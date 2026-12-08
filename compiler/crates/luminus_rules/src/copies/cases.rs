//! A sequence and a case in a copy (`copies.rs`): each statement that
//! runs, and of a case the arm a known value takes, or every arm. A build
//! places the names each statement and each arm binds, a slot for a
//! field in the program of a value in the program, and writes a case as a
//! `Take` or a `Match`, a loop as a `Join` and a label as a `Label`.
//!
//! tidy(raw_constructor_number): the copies name a constructor by its number in its type, as
//! data that holds no term of the rules
//!
//! Time: each statement once, and each arm walked once. Space: a frame
//! of the sequence's names, and the parts pushed.

use super::writing::{Placed, Writing, Written};
use super::{CaseWalked, CopyFails, Part, Sequence, Stands, Statement};
use luminus_copies::{Node, Slot};
use luminus_rules_block_in_work::layer::HoldsWork;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::ConstructorsForRules;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_rules_conversion::weak_head::SettledHead;
use luminus_rules_use_count::layer::HoldsCounting;
use luminus_rules_use_count::log::Given;
use luminus_rules_use_count::rules_only::CompiledForRules;
use luminus_rules_use_count::rules_only::ConstantForRules;
use luminus_structures::Id;
use luminus_terms::Term;

use crate::admission::check::Check;
use crate::value::{Environment, Instance, RigidNode, Value};
use luminus_rules_block_in_work::run::{Refusal, Rule, Wrong};
use luminus_rules_conversion::class::Held;

/// How each field of a value is held in the program, none where it is
/// erased, with its type.
type FieldsHeld = Vec<(Option<Held>, Value)>;

/// Where the value a case takes apart is, for a build.
#[derive(Clone, Copy)]
enum Taken {
    /// In the program, of its type where the walk knows it.
    Runs(Option<Value>),
    /// A value the checker computed.
    Known,
    /// Not in the program.
    Erased,
}

impl<'s> Check<'s> {
    /// How each of the first `count` fields of a value of `type_` is held
    /// in the program, none where it is erased, with its type: of a tuple,
    /// or of the constructor of that number, or of the one constructor of
    /// a `type` where none is given. The fields are given their values
    /// where they are known, new variables where not. None where the type
    /// is of no such form.
    pub(super) fn fields_held(
        &mut self,
        type_: Value,
        constructor: Option<luminus_terms::ConstructorNumber>,
        values: Option<&[Value]>,
        count: usize,
    ) -> Rule<Option<FieldsHeld>> {
        let settled = self.converting().settled_head(type_)?;
        let mut telescope = match (settled.head(), constructor) {
            (SettledHead::TupleType(closure), None) => self.converting().telescope_of(closure)?,
            _ => {
                let Some(former) = settled.member_applied(self.machine.region()) else {
                    return Ok(None);
                };
                let mentions = self
                    .machine
                    .constructor_mentions(&self.writer, former.mention());
                let mention = match (constructor, &mentions[..]) {
                    (Some(number), _) => number.item(&mentions).copied(),
                    (None, [one]) => Some(*one),
                    (None, _) => None,
                };
                let Some(mention) = mention else {
                    return Ok(None);
                };
                let (Some(telescope), _) = self.converting().fields_of(former, mention)? else {
                    return Ok(None);
                };
                telescope
            }
        };
        let mut fields = Vec::with_capacity(count);
        for field in 0..count {
            if telescope.given() >= telescope.count() {
                return Ok(None);
            }
            let mark = self.converting().next_binder(&telescope)?.mark;
            let type_ = self.converting().parameter(&telescope)?;
            let held =
                self.counting()
                    .held_where_given(Held::Linear, type_, mark, Given::field())?;
            fields.push((held, type_));
            match values.and_then(|values| values.get(field)) {
                Some(&value) => self.converting().give(&mut telescope, value)?,
                None => {
                    self.converting().bind(&mut telescope)?;
                }
            }
        }
        Ok(Some(fields))
    }

    /// Places the names a build binds to the fields of a value in a slot
    /// of the frame, each where the type says it is held: a new slot bound
    /// to the field, or erased. The statements binding them, in order.
    pub(super) fn place_fields(
        writing: &mut Writing,
        (frame, first): (crate::value::Frame, u32),
        value: Slot,
        fields: &[(Option<Held>, Value)],
    ) -> Vec<Written> {
        let mut written = Vec::new();
        for (field, &(held, type_)) in fields.iter().enumerate() {
            let at = first + field as u32;
            match held {
                Some(Held::Linear | Held::Free) => {
                    let slot = writing.slot(type_);
                    writing.place(frame, at, Placed::Slot(slot));
                    let local = writing.copies.node(Node::Local(value));
                    let read = writing.copies.node(Node::Field {
                        value: local,
                        field: field as u32,
                    });
                    written.push(Written::Bind(Some(slot), read));
                }
                Some(Held::Ghost | Held::Tracked) | None => {
                    writing.place(frame, at, Placed::Erased);
                }
            }
        }
        written
    }

    /// The environment of a branch whose fields are not known: a new
    /// variable for each name, of its field's type where the type of
    /// the scrutinee gives it.
    fn under_new_fields(
        &mut self,
        instance: Instance,
        environment: Environment,
        branch: luminus_terms::Branch,
        scrutinee_type: Option<Value>,
        constructor: Option<luminus_terms::ConstructorNumber>,
    ) -> Rule<Environment> {
        let form = self.machine.branch_form(&self.writer, instance, branch);
        let names = form.names.len();
        let fields = names - form.hypotheses.len();
        if names == 0 {
            return Ok(environment);
        }
        let mut types = Vec::with_capacity(names);
        if let (Some(type_), Some(number)) = (scrutinee_type, constructor)
            && let Some(former) = self
                .converting()
                .settled_head(type_)?
                .member_applied(self.machine.region())
        {
            let mentions = self
                .machine
                .constructor_mentions(&self.writer, former.mention());
            if let Some(&mention) = number.item(&mentions)
                && let (Some(mut telescope), _) = self.converting().fields_of(former, mention)?
            {
                while telescope.given() < telescope.count() && types.len() < fields {
                    types.push(self.converting().parameter(&telescope)?);
                    self.converting().bind(&mut telescope)?;
                }
            }
        }
        let frame = self.state_mut().values().frame(environment, names);
        for slot in 0..names {
            let type_ = types.get(slot).copied().unwrap_or(Value::sort(None));
            let local = self.state_mut().values().local(type_);
            self.state_mut()
                .values()
                .give_in_frame(frame, slot as u32, local);
        }
        Ok(Environment::of(environment, frame, names as u32))
    }

    /// A sequence that runs, statement by statement: each name it binds
    /// in the program has a layout, a constant computes, and every value
    /// bound is walked where the count's rule does not erase it: a value
    /// not written `ghost` is code whatever the class of its type
    /// (`language/syntax.md`, Bindings). Its result stands where the
    /// sequence does. A case is looked at by no binder the
    /// copy erases where it has several arms, its rest among them; a
    /// value the copy knows taken apart goes on with its constructor's
    /// arm alone, the rest of the sequence or a branch; and any other
    /// walks every arm.
    ///
    /// A build writes at `writes` each value bound that runs, to a slot
    /// where its name is in the program, and places each name; a case it
    /// decides is no statement, and a statement of another kind is not
    /// written yet. The sequence is finished once its parts are walked
    /// (`writing.rs`).
    pub(super) fn copy_sequence(
        &mut self,
        (layout, mut writes): (Option<RigidNode>, Option<(&mut Writing, Id<Node>)>),
        (instance, environment, stands): (Instance, Environment, Stands),
        sequence: &Sequence<'_>,
        erased: &[crate::value::Local],
        parts: &mut Vec<Part>,
    ) -> Result<Option<CopyFails>, Refusal> {
        let length = parts.len();
        let frame = self
            .state_mut()
            .values()
            .frame(environment, sequence.slots as usize);
        let mut given = 0;
        let mut others = sequence.others.iter();
        let mut written = Vec::new();
        let place = |writes: &mut Option<(&mut Writing, Id<Node>)>, at: u32, placed: Placed| {
            if let Some((writing, _)) = writes {
                writing.place(frame, at, placed);
            }
        };
        for statement in sequence.statements {
            let inside = Environment::of(environment, frame, given);
            let here = |term| Part {
                term,
                environment: inside,
                stands: Stands::UNTYPED,
                fills: None,
            };
            match *statement {
                Statement::Bind {
                    type_,
                    mark,
                    constant,
                    value,
                } => {
                    let type_ = { self.machine.evaluate(&self.writer, instance, type_, inside) }?;
                    let bound = { self.machine.argument(&self.writer, instance, value, inside) }?;
                    if constant {
                        if let Some(stuck) = self.counting().stuck_at(bound, Some(type_))? {
                            return Ok(Some(CopyFails::Stuck(stuck)));
                        }
                        place(&mut writes, given, Placed::Known);
                    } else if let Some(held) = self.counting().held_where_given(
                        Held::Linear,
                        type_,
                        mark,
                        Given::name(),
                    )? {
                        let in_program = matches!(held, Held::Linear | Held::Free);
                        if in_program && let Some(fails) = self.laid_out(layout, type_)? {
                            return Ok(Some(fails));
                        }
                        let mut fills = None;
                        if let Some((writing, _)) = writes.as_mut() {
                            let slot = in_program.then(|| writing.slot(type_));
                            let node = writing.copies.reserve();
                            let placed = slot.map_or(Placed::Erased, Placed::Slot);
                            writing.place(frame, given, placed);
                            written.push(Written::Bind(slot, node));
                            fills = Some(node);
                        }
                        parts.push(Part {
                            term: value,
                            environment: inside,
                            stands: Stands {
                                type_: Some(type_),
                                held,
                            },
                            fills,
                        });
                    } else {
                        place(&mut writes, given, Placed::Erased);
                    }
                    self.state_mut().values().give_in_frame(frame, given, bound);
                    given += 1;
                }
                Statement::Open { value, names } => {
                    let opened_value =
                        { self.machine.argument(&self.writer, instance, value, inside) }?;
                    let mut projected = Vec::with_capacity(names as usize);
                    for field in 0..names {
                        projected.push(self.machine.project(&self.writer, opened_value, field)?);
                    }
                    let mut part = here(value);
                    // The names of a value erased are erased, and those of
                    // a value the checker computed are known; a value in a
                    // slot gives each field in the program a slot. A value
                    // in no slot, as the result of a call, is bound to a
                    // slot of its own first, where its type is in the
                    // program, and is what runs in it where it is not.
                    if let Some((writing, _)) = writes.as_mut() {
                        let mut opened =
                            match self.machine.form(&self.writer, instance, value).variable() {
                                Some(index) => {
                                    let (at, position) = self.machine.place_of(inside, index)?;
                                    writing.placed(at, position).or(writing.outside())
                                }
                                None => None,
                            };
                        if opened.is_none()
                            && let Some(type_) = self.converting().matched_type(opened_value)?
                        {
                            let held = self.converting().held(None, type_, Held::Linear)?;
                            let placed = writing.held(held, type_);
                            let node = writing.copies.reserve();
                            written.push(Written::Bind(
                                match placed {
                                    Placed::Slot(slot) => Some(slot),
                                    Placed::Erased | Placed::Known | Placed::Join(_) => None,
                                },
                                node,
                            ));
                            part.stands = Stands {
                                type_: Some(type_),
                                held,
                            };
                            part.fills = Some(node);
                            opened = Some(placed);
                        }
                        let fields = match opened {
                            Some(Placed::Slot(slot)) => {
                                let type_ = writing.slot_type(slot);
                                let count = names as usize;
                                self.fields_held(type_, None, Some(&projected), count)?
                            }
                            _ => None,
                        };
                        match (opened, fields) {
                            (Some(Placed::Erased), _) | (Some(Placed::Known), _) => {
                                let placed = opened.unwrap_or(Placed::Erased);
                                for field in 0..names {
                                    writing.place(frame, given + field, placed);
                                }
                            }
                            (Some(Placed::Slot(slot)), Some(fields)) => {
                                let at = (frame, given);
                                written.extend(Self::place_fields(writing, at, slot, &fields));
                            }
                            _ => written.push(Written::Unwritten),
                        }
                    }
                    parts.push(part);
                    for (field, projected) in projected.into_iter().enumerate() {
                        self.state_mut().values().give_in_frame(
                            frame,
                            given + field as u32,
                            projected,
                        );
                    }
                    given += names;
                }
                Statement::Case { scrutinee, rest } => {
                    let (arms, default) = others.next().ok_or(Wrong::malformed())?;
                    let case = (scrutinee, &arms[..], *default);
                    let into = Some((frame, given, rest));
                    let writing = writes.as_mut().map(|(writing, _)| &mut **writing);
                    let at = (instance, inside, stands);
                    match self.copy_case((writing, None), at, case, into, erased, parts)? {
                        CaseWalked::Past(names, statement) => {
                            given += names;
                            written.extend(statement);
                        }
                        CaseWalked::Ends(fails, value) => {
                            if let (Some((writing, node)), Some(result)) = (writes, value) {
                                writing.wait(length, node, written, result);
                            }
                            return Ok(fails);
                        }
                    }
                }
                Statement::Join { type_, value, rest } => {
                    let type_ = { self.machine.evaluate(&self.writer, instance, type_, inside) }?;
                    let join = self.state_mut().values().local(type_);
                    self.state_mut().values().give_in_frame(frame, given, join);
                    given += 1;
                    let held = self.converting().held(None, type_, Held::Linear)?;
                    // A build binds a join point to its function, and a
                    // label to its entry, its parameters placed below; its
                    // name is the statement, which a call of it jumps to.
                    let mut fills = None;
                    let mut label = None;
                    if let Some((writing, _)) = writes.as_mut() {
                        let value = writing.copies.reserve();
                        fills = Some(value);
                        let statement = match rest {
                            None => writing.copies.node(Node::Join { function: value }),
                            Some(_) => {
                                let statement = writing.copies.reserve();
                                label = Some((statement, value));
                                statement
                            }
                        };
                        writing.place(frame, given - 1, Placed::Join(statement));
                        written.push(Written::Statement(statement));
                    }
                    parts.push(Part {
                        term: value,
                        environment: Environment::of(environment, frame, given),
                        stands: Stands {
                            type_: Some(type_),
                            held,
                        },
                        fills,
                    });
                    // A label: its parameters are names of the rest.
                    if let Some(count) = rest {
                        let mut telescope = match self.converting().telescope(type_) {
                            Ok(telescope) => Some(telescope),
                            Err(Refusal::Wrong(Wrong::Bound(budget))) => {
                                return Err(Wrong::Bound(budget).into());
                            }
                            Err(_) => None,
                        };
                        let mut parameters = Vec::with_capacity(count as usize);
                        for slot in 0..count {
                            let type_ = match &mut telescope {
                                Some(telescope) if telescope.given() < telescope.count() => {
                                    let type_ = self.converting().parameter(telescope)?;
                                    if let Some((writing, _)) = writes.as_mut() {
                                        let mark = self.converting().next_binder(telescope)?.mark;
                                        let held =
                                            self.converting().held(mark, type_, Held::Linear)?;
                                        let placed = writing.held(held, type_);
                                        writing.place(frame, given + slot, placed);
                                        parameters.push(writing.binder_node(placed));
                                    }
                                    self.converting().bind(telescope)?;
                                    type_
                                }
                                _ => {
                                    if let Some((writing, _)) = writes.as_mut() {
                                        parameters.push(writing.copies.node(Node::Unwritten));
                                    }
                                    Value::sort(None)
                                }
                            };
                            let parameter = self.state_mut().values().local(type_);
                            self.state_mut()
                                .values()
                                .give_in_frame(frame, given + slot, parameter);
                        }
                        if let (Some((writing, _)), Some((statement, entry))) =
                            (writes.as_mut(), label)
                        {
                            let parameters = writing.copies.list(&parameters);
                            writing
                                .copies
                                .write(statement, Node::Label { parameters, entry });
                        }
                        given += count;
                    }
                }
            }
        }
        let mut fills = None;
        if let Some((writing, node)) = writes {
            let result = writing.copies.reserve();
            writing.wait(length, node, written, result);
            fills = Some(result);
        }
        parts.push(Part {
            term: sequence.result,
            environment: Environment::of(environment, frame, sequence.slots),
            stands,
            fills,
        });
        Ok(None)
    }

    /// A case written in a body, in the environment it stands in: a
    /// statement, whose rest gives the names of `into`, the frame of its
    /// sequence, from the names given there on, or a `match`. The value it
    /// takes apart is a part, and the arm it takes another; where that
    /// value waits, every arm is, and the rest goes on over new
    /// variables. An arm stands where the case does. An erased value
    /// taken apart by more than one arm stops the copy.
    ///
    /// A build places the names of each arm walked: a slot for each field
    /// in the program where the value taken apart is, known where the
    /// checker computed it, erased where it is not in the program. Where
    /// the value is in the program, it writes the case as it is written,
    /// a `Take` for a statement and a `Match` for a `match`, with the arms
    /// walked; where it is not, the arm taken is the value. The case gives
    /// the statement it writes where the sequence goes on, and where it
    /// ends, the node of its value: `fills` for a `match`.
    #[allow(clippy::too_many_arguments, clippy::too_many_lines)]
    pub(super) fn copy_case(
        &mut self,
        (mut writing, fills): (Option<&mut Writing>, Option<Id<Node>>),
        (instance, inside, stands): (Instance, Environment, Stands),
        (scrutinee, arms, default): (
            Term,
            &[(luminus_terms::ConstructorNumber, luminus_terms::Branch)],
            Option<luminus_terms::Branch>,
        ),
        into: Option<(
            crate::value::Frame,
            u32,
            (luminus_terms::ConstructorNumber, u32, u32),
        )>,
        erased: &[crate::value::Local],
        parts: &mut Vec<Part>,
    ) -> Result<CaseWalked, Refusal> {
        let length = parts.len();
        let taken = self
            .machine
            .evaluate(&self.writer, instance, scrutinee, inside)?;
        // Where the value taken apart is, for a build.
        let (taken_at, scrutinee_node) = match writing.as_deref_mut() {
            Some(writing) => {
                let at = self.taken_at(writing, (instance, inside), scrutinee, taken)?;
                let node = matches!(at, Taken::Runs(_)).then(|| writing.copies.reserve());
                (Some(at), node)
            }
            None => (None, None),
        };
        parts.push(Part {
            term: scrutinee,
            environment: inside,
            stands: Stands::UNTYPED,
            fills: scrutinee_node,
        });
        // What the copy knows, with no definition opened: a value that
        // only running the program would give is not known here.
        let taken = self.converting().settled_forced(taken)?;
        let count = arms.len() + usize::from(default.is_some()) + usize::from(into.is_some());
        if let Some(local) = taken.local()
            && erased.contains(&local)
            && count > 1
        {
            return Ok(CaseWalked::Ends(Some(CopyFails::Erases), None));
        }
        let taken = taken.value();
        let constructor = into.map(|(_, _, (constructor, ..))| constructor);
        // The node of the value where the case ends, for a build.
        let ending = |writing: &mut Writing| fills.unwrap_or_else(|| writing.copies.reserve());
        match self.machine.taken(&self.writer, taken)? {
            Some((number, arguments)) if Some(number) == constructor => {
                let Some((frame, given, (_, names, hypotheses))) = into else {
                    return Err(Wrong::malformed().into());
                };
                let fields = names - hypotheses;
                let of_fields = arguments.first(fields).ok_or(Wrong::malformed())?;
                let mut values = Vec::with_capacity(fields as usize);
                for field in 0..fields {
                    let value = self
                        .machine
                        .region()
                        .argument(of_fields, field)
                        .ok_or(Wrong::malformed())?;
                    values.push(value);
                    self.state_mut()
                        .values()
                        .give_in_frame(frame, given + field, value);
                }
                for hypothesis in fields..names {
                    let proof = self.state_mut().values().local(Value::sort(None));
                    self.state_mut()
                        .values()
                        .give_in_frame(frame, given + hypothesis, proof);
                }
                let mut statement = None;
                if let (Some(writing), Some(at)) = (writing, taken_at) {
                    let arm = (number, (frame, given), (names, fields));
                    let placed = self.place_arm(writing, at, arm, Some(&values))?;
                    if let (Taken::Runs(_), Some(scrutinee)) = (at, scrutinee_node) {
                        let fields = writing.copies.list(&placed);
                        let others = writing.copies.list(&[]);
                        let take = writing.copies.node(Node::Take {
                            scrutinee,
                            constructor: number.raw(),
                            fields,
                            others,
                        });
                        statement = Some(Written::Take {
                            take,
                            scrutinee,
                            alone: true,
                        });
                    }
                }
                Ok(CaseWalked::Past(names, statement))
            }
            // Of another constructor, the sequence is its arm; a case
            // with none for it goes nowhere: the rule found that no value
            // of it reaches the case.
            Some((number, arguments)) => {
                let Some(arm) = arms
                    .iter()
                    .find(|(arm, _)| *arm == number)
                    .map(|(_, branch)| *branch)
                    .or(default)
                else {
                    let value = writing.map(|writing| {
                        let node = ending(writing);
                        let scrutinee =
                            scrutinee_node.unwrap_or_else(|| writing.copies.node(Node::Erased));
                        writing.wait_case(length, node, scrutinee, Vec::new());
                        node
                    });
                    return Ok(CaseWalked::Ends(None, value));
                };
                let (environment, body, names, fields) = {
                    let form = self.machine.branch_form(&self.writer, instance, arm);
                    let names = form.names.len() as u32;
                    let fields = names - form.hypotheses.len() as u32;
                    let of_fields = arguments.first(fields).ok_or(Wrong::malformed())?;
                    let body = form.body;
                    Ok::<_, Wrong>((
                        self.machine.under_names(
                            &self.writer,
                            instance,
                            inside,
                            of_fields,
                            form,
                        )?,
                        body,
                        names,
                        fields,
                    ))
                }?;
                let mut body_fills = None;
                let mut value = None;
                if let (Some(writing), Some(at), Some(frame)) =
                    (writing, taken_at, environment.frame())
                {
                    let node = ending(writing);
                    value = Some(node);
                    let mut values = Vec::with_capacity(fields as usize);
                    for field in 0..fields {
                        let projected = self.machine.project(&self.writer, taken, field)?;
                        values.push(projected);
                    }
                    let arm = (number, (frame, 0), (names, fields));
                    let placed = self.place_arm(writing, at, arm, Some(&values))?;
                    match (at, scrutinee_node) {
                        (Taken::Runs(_), Some(scrutinee)) => {
                            let body = writing.copies.reserve();
                            body_fills = Some(body);
                            let fields = writing.copies.list(&placed);
                            let arm = writing.copies.node(Node::Arm {
                                constructor: Some(number.raw()),
                                fields,
                                body,
                            });
                            writing.wait_case(length, node, scrutinee, vec![(arm, body)]);
                        }
                        _ => body_fills = Some(node),
                    }
                }
                parts.push(Part {
                    term: body,
                    environment,
                    stands,
                    fills: body_fills,
                });
                Ok(CaseWalked::Ends(None, value))
            }
            None => {
                let type_ = self.converting().matched_type(taken)?;
                let mut written = Vec::new();
                for &(number, branch) in arms {
                    let environment =
                        self.under_new_fields(instance, inside, branch, type_, Some(number))?;
                    let form = self.machine.branch_form(&self.writer, instance, branch);
                    let names = form.names.len() as u32;
                    let fields = names - form.hypotheses.len() as u32;
                    let body = form.body;
                    let mut body_fills = None;
                    if let (Some(writing), Some(at)) = (writing.as_deref_mut(), taken_at) {
                        let placed = match environment.frame() {
                            Some(frame) => {
                                let arm = (number, (frame, 0), (names, fields));
                                self.place_arm(writing, at, arm, None)?
                            }
                            None => Vec::new(),
                        };
                        let node = writing.copies.reserve();
                        body_fills = Some(node);
                        written.push((Some(number.raw()), placed, node));
                    }
                    parts.push(Part {
                        term: body,
                        environment,
                        stands,
                        fills: body_fills,
                    });
                }
                if let Some(branch) = default {
                    let environment =
                        self.under_new_fields(instance, inside, branch, None, None)?;
                    let body = self
                        .machine
                        .branch_form(&self.writer, instance, branch)
                        .body;
                    let mut body_fills = None;
                    if let Some(writing) = writing.as_deref_mut() {
                        let node = writing.copies.reserve();
                        body_fills = Some(node);
                        written.push((None, Vec::new(), node));
                    }
                    parts.push(Part {
                        term: body,
                        environment,
                        stands,
                        fills: body_fills,
                    });
                }
                // Each arm written, and the node of the value taken apart.
                // Each arm written, with its body.
                let arms_written = |writing: &mut Writing| {
                    let arms: Vec<(Id<Node>, Id<Node>)> = written
                        .iter()
                        .map(|(constructor, placed, body)| {
                            let fields = writing.copies.list(placed);
                            let arm = writing.copies.node(Node::Arm {
                                constructor: *constructor,
                                fields,
                                body: *body,
                            });
                            (arm, *body)
                        })
                        .collect();
                    let scrutinee =
                        scrutinee_node.unwrap_or_else(|| writing.copies.node(Node::Erased));
                    (scrutinee, arms)
                };
                let Some((frame, given, (rest, names, hypotheses))) = into else {
                    let value = writing.map(|writing| {
                        let node = ending(writing);
                        // A case of no arm on a value not in the program is
                        // a proof that nothing reaches it, which nothing
                        // reads.
                        if written.is_empty() && scrutinee_node.is_none() {
                            writing.copies.write(node, Node::Erased);
                            return node;
                        }
                        let (scrutinee, arms) = arms_written(writing);
                        writing.wait_case(length, node, scrutinee, arms);
                        node
                    });
                    return Ok(CaseWalked::Ends(None, value));
                };
                for slot in 0..names {
                    let local = self.state_mut().values().local(Value::sort(None));
                    self.state_mut()
                        .values()
                        .give_in_frame(frame, given + slot, local);
                }
                let mut statement = None;
                if let (Some(writing), Some(at)) = (writing, taken_at) {
                    let arm = (rest, (frame, given), (names, names - hypotheses));
                    let placed = match type_ {
                        Some(_) => self.place_arm(writing, at, arm, None)?,
                        None => Vec::new(),
                    };
                    let (scrutinee, others) = arms_written(writing);
                    let alone = others.is_empty();
                    let others: Vec<Id<Node>> = others.into_iter().map(|(arm, _)| arm).collect();
                    let others = writing.copies.list(&others);
                    let fields = writing.copies.list(&placed);
                    let take = writing.copies.node(Node::Take {
                        scrutinee,
                        constructor: rest.raw(),
                        fields,
                        others,
                    });
                    statement = Some(Written::Take {
                        take,
                        scrutinee,
                        alone,
                    });
                }
                Ok(CaseWalked::Past(names, statement))
            }
        }
    }

    /// Where the value a case takes apart is, for a build: in the program,
    /// of its type; a value the checker computed; or erased.
    fn taken_at(
        &mut self,
        writing: &Writing,
        (instance, inside): (Instance, Environment),
        scrutinee: Term,
        taken: Value,
    ) -> Result<Taken, Refusal> {
        // The variable it is read from, through the solutions of unknowns
        // and the fields taken, innermost last.
        let (mut term, mut environment) = (scrutinee, inside);
        let mut fields = Vec::new();
        let placed = loop {
            let form = self.machine.form(&self.writer, instance, term);
            if let Some((unknown, under)) = form.unknown() {
                let Some(solution) = luminus_terms::Read::solution(&*self.writer, unknown) else {
                    break None;
                };
                term = solution;
                environment = self.machine.outside(environment, under)?;
            } else if let Some((value, field)) = form.projection() {
                fields.push(field);
                term = value.term();
            } else {
                let Some(index) = form.variable() else {
                    break None;
                };
                let (frame, position) = self.machine.place_of(environment, index)?;
                break writing.placed(frame, position).or(writing.outside());
            }
        };
        match placed {
            Some(Placed::Erased) => return Ok(Taken::Erased),
            Some(Placed::Known) => return Ok(Taken::Known),
            Some(Placed::Slot(slot)) => {
                let mut type_ = writing.slot_type(slot);
                // Each field taken, held as the type it is taken from says.
                let mut each = fields.into_iter().rev();
                loop {
                    let Some(field) = each.next() else {
                        return Ok(Taken::Runs(Some(type_)));
                    };
                    let count = field as usize + 1;
                    let held = self.fields_held(type_, None, None, count)?;
                    match held.as_ref().and_then(|held| held.last()) {
                        Some(&(Some(Held::Linear | Held::Free), field_type)) => type_ = field_type,
                        Some((Some(Held::Ghost | Held::Tracked) | None, _)) => {
                            return Ok(Taken::Erased);
                        }
                        None => break,
                    }
                }
            }
            Some(Placed::Join(_)) | None => {}
        }
        Ok(match self.converting().matched_type(taken)? {
            Some(type_) => match self.converting().held(None, type_, Held::Linear)? {
                Held::Ghost | Held::Tracked => Taken::Erased,
                Held::Linear | Held::Free => Taken::Runs(Some(type_)),
            },
            None => Taken::Runs(None),
        })
    }

    /// Places the names of an arm: its fields, from `first` on in the
    /// frame, then its hypotheses, which are erased. A field is a new slot
    /// where the value taken apart is in the program and the field is
    /// too, known where the checker computed the value, and erased where
    /// it is not. The node of each field, its slot or erased.
    fn place_arm(
        &mut self,
        writing: &mut Writing,
        at: Taken,
        (constructor, (frame, first), (names, fields)): (
            luminus_terms::ConstructorNumber,
            (crate::value::Frame, u32),
            (u32, u32),
        ),
        values: Option<&[Value]>,
    ) -> Result<Vec<Id<Node>>, Refusal> {
        let held = match at {
            Taken::Runs(Some(type_)) => {
                self.fields_held(type_, Some(constructor), values, fields as usize)?
            }
            Taken::Runs(None) | Taken::Erased | Taken::Known => None,
        };
        let mut nodes = Vec::with_capacity(fields as usize);
        for field in 0..fields {
            let placed = match (at, &held) {
                (Taken::Known, _) => Placed::Known,
                (Taken::Runs(_), Some(held)) => match held.get(field as usize) {
                    Some(&(Some(held), type_)) => writing.held(held, type_),
                    Some((None, _)) | None => Placed::Erased,
                },
                (Taken::Runs(_), None) => {
                    nodes.push(writing.copies.node(Node::Unwritten));
                    continue;
                }
                (Taken::Erased, _) => Placed::Erased,
            };
            writing.place(frame, first + field, placed);
            nodes.push(writing.binder_node(placed));
        }
        for hypothesis in fields..names {
            writing.place(frame, first + hypothesis, Placed::Erased);
        }
        Ok(nodes)
    }
}

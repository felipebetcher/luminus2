//! The reading of decided equality: a value interned as a node of the
//! closure, brought to its normal form one level at a time.
//!
//! **The reading.** Each side of the goal and of each hypothesis is
//! brought to its normal form by computation, one level at a time, and
//! interned as nodes of the closure: a call of a member, stuck, or a
//! member that never unfolds at its arguments, is its head applied to the
//! nodes of its arguments, a list literal read as its constructors; any
//! other value is a leaf, one leaf for values that convert at types that
//! convert, so a variable read at two types is two leaves. What congruence
//! does at each argument of a head is read off its type once: a binder the
//! result reads is fixed, a proposition is skipped, a binder whose type
//! reads an earlier one is a cast position, the others are compared,
//! numbers among them.
//! A constructor states its type and its number, and takes apart each
//! field whose type reads no other field; `.Class` of a quotient takes
//! none apart. A constructor of a proposition is a member as any other:
//! there `Equal` is `Unit`, so it is neither taken apart nor told from
//! another. Which of the three a constructor is, is the rules' reading
//! of its type (`Check::values_at`), the one the rows of `Equal` make,
//! and a goal whose sides are two proofs of one proposition is
//! `.Reflexivity`. Its fixed positions are the parameters of its type: the
//! indices its result reads are those of the type its node is read at,
//! and a constructor of a `type` with an index has a head for each run of
//! the nodes of those indices (`head_of`), as CIC^obs reads such a type by
//! Fordism, so two values of one type meet where their fields do. A value
//! of a tuple type or of a `type` of one constructor, with an index or
//! none, is read as that constructor at its fields (`eta`), as `Equal`
//! reads it. Only the searcher reads this way: the rules type the
//! proof, and reads no closure.
//!
//! **A list seen as an array** is the list under a head of its own, one
//! for each array type, whose congruence is the prelude's
//! `equal_contents_give_equal_arrays` (`seen_node`): an equation at
//! `List(Content(T))` is then one of the arrays the lists are, and the
//! node writes back the array as written. A variable of an array type
//! is still a leaf of its own beside the list it is.
//!
//! **Casts.** Where two calls would be one but at a cast position, the
//! argument of the one is cast to the type the other's has there and read
//! as a node (`language/theory.md`, a field whose type mentions earlier
//! fields; observational type theory's dependent pair), and the closure
//! makes the two one where that node meets the other's argument. Its
//! proof is the congruence over the tuple of the position and the ones
//! whose types read it (`congruence_of_tuple`). A cast that does not
//! compute holds its proof as a term, which the closure has not found
//! when it reads it, so it is a node only where its value is a call: the
//! same call at the arguments the second type holds where the call's
//! result reads them, which the cast is where the closure makes those
//! arguments one (`language/proofs.md`, Decided equality; `cast_of_call`,
//! `CastNode::Call`), its proof the cast along the tuple of each argument
//! and its equation (`proof.rs`, `cast_of_call`). Lean's congruence closure for dependent
//! types (Selsam and de Moura, IJCAR 2016) lets a class hold values of
//! two types under `HEq` instead; asking the cast keeps each class at one
//! type, and the injectivity of constructors class by class.
//!
//! Time: each value once a level, and each position of a head once, with
//! a lookup of the view of its type; a head of a constructor of a `type`
//! with an index found among those of its member by the nodes of its
//! indices. Space: the nodes.

use super::*;
use luminus_rules::ValueForm;

/// The node of a value of a type, brought to its normal form one level at
/// a time.
pub(crate) fn intern<'s>(
    check: &mut Searching<'_, 's>,
    reader: &mut Reader,
    value: Value,
    type_: Value,
) -> Stopping<Node> {
    check.nested(|check| intern_level(check, reader, value, type_, false))
}

/// The node of a value as it stands, a value of a record not read as its
/// constructor: what a field of it is the field of.
fn intern_plain<'s>(
    check: &mut Searching<'_, 's>,
    reader: &mut Reader,
    value: Value,
    type_: Value,
) -> Stopping<Node> {
    check.nested(|check| intern_level(check, reader, value, type_, true))
}

/// The node of a value, or the one it was read as before. A reading that
/// met a record being expanded read it as a leaf, which it does not read
/// as elsewhere, so that reading is not kept; any other is, inside an
/// expansion as outside.
// tidy(decides converts_with_parts_open): decided equality reads a goal: a node met again
fn intern_level<'s>(
    check: &mut Searching<'_, 's>,
    reader: &mut Reader,
    value: Value,
    type_: Value,
    plain: bool,
) -> Stopping<Node> {
    let key = (value, plain);
    if let Some(&(read_at, node)) = reader.interned.get(&key)
        && check.asking().converts_with_parts_open(read_at, type_)?
    {
        return Ok(node);
    }
    let cuts = reader.cuts;
    let node = intern_once(check, reader, value, type_, plain)?;
    if reader.cuts == cuts {
        reader.interned.insert(key, (type_, node));
    }
    Ok(node)
}

/// The calls written inside a value whose head has a rule with a
/// condition and that compute to a value form, each a node of its own as
/// it stands, given to the closure as equal to what it computes to
/// (`.Reflexivity`, the two convert). A value is interned as it
/// computes, so a call it computes past, as
/// `fixed_integer_bytes(from_numbers(s, w, values))`, which opens to its
/// bytes, would otherwise be no node, and the rules with a condition,
/// matched at the nodes that are calls (`conditional.rs`), would never
/// meet it: the terms of the problem, the sides of the goal and of the
/// equations in scope, are the triggers, as an SMT solver instantiates at
/// the terms it was given. A value is looked at once a reader. O(the
/// calls written, through the arguments of calls and constructors), in a
/// loop.
// tidy(decides shape): decided equality: the calls a goal writes, rigid or waiting
// tidy(ends): each value once, by `written`
pub(super) fn written_calls(
    check: &mut Searching<'_, '_>,
    reader: &mut Reader,
    value: Value,
) -> Stopping<()> {
    let mut work = vec![value];
    while let Some(value) = work.pop() {
        let value = check.checker.rules.converting().read_through(value)?;
        if !reader.written.insert(value) {
            continue;
        }
        let arguments = {
            let shape = check.typing().shape(value)?.0;
            match shape.member_applied() {
                Some((_, Some(arguments))) => arguments,
                Some((_, None)) | None => {
                    if let Some(neutral) = shape.neutral() {
                        match called(&check.checker.rules, neutral) {
                            Some((_, _, arguments)) => arguments,
                            None => continue,
                        }
                    } else {
                        continue;
                    }
                }
            }
        };
        for position in 0..arguments.count() {
            work.push(
                check
                    .checker
                    .rules
                    .converting()
                    .argument_at(arguments, position)?,
            );
        }
        // A number the arithmetic reads by its operation stays its call
        // already (`computed`).
        if !check.checker.rules.converting().has_conditional_rule(value)
            || check
                .checker
                .rules
                .converting()
                .is_number_operation(value)?
        {
            continue;
        }
        let Some(type_) = check.typing().type_of_value(value)? else {
            continue;
        };
        // A call that stays stuck is read as the last call met, as it
        // stands, which the rules meet already (`computed`); one that
        // computes to a value form only by what a refinement in force
        // gave, as a case of a split, is read as the refinement computes
        // it, its call as written no term of the problem there: read so,
        // it named splits of numbers the cases did not end
        // (`tests/memory/cells.lus`, `stepped`).
        let start = check.checker.rules.converting().reading_starts();
        let opened = computed(&mut check.asking(), value)?;
        if check.checker.rules.converting().rests_on(start).refined
            || check
                .checker
                .rules
                .converting()
                .settled_forced(opened)?
                .neutral()
                .is_some()
        {
            continue;
        }
        let computed = intern(check, reader, value, type_)?;
        let read = reader.nodes[computed.0 as usize].value;
        let Some(call) = call_node(check, reader, value, type_)? else {
            continue;
        };
        if reader.closure.class_name(call) == reader.closure.class_name(computed) {
            continue;
        }
        let of = reader.nodes[computed.0 as usize].type_;
        let Some((proof, stated)) =
            luminus_checker_goals::lemmas::reflexive(&mut check.asking(), of, value, read)?
        else {
            continue;
        };
        let place = reader.closure.equation(call, computed);
        debug_assert_eq!(place as usize, reader.equations.len());
        reader.equations.push(Given {
            proof,
            type_: stated,
            after_steps: false,
        });
    }
    Ok(())
}

// tidy(decides shape): decided equality: a term as written, by every head the closure interns
// tidy(decides converts_with_parts_open): decided equality reads a goal: a value met again
fn intern_once<'s>(
    check: &mut Searching<'_, 's>,
    reader: &mut Reader,
    value: Value,
    type_: Value,
    plain: bool,
) -> Stopping<Node> {
    if let Some(node) = seen_node(check, reader, value, type_)? {
        return Ok(node);
    }
    let mut read = computed(&mut check.asking(), value)?;
    // A list written as a literal is its constructors, as the rules
    // read it: `[a]` is `.Prepend(a, .Nil)`. A number stays a leaf,
    // which the arithmetic reads.
    if let Some(literal) = check.typing().shape(read)?.0.literal()
        && let Some(_) = check.checker.rules.literal(literal).list()
    {
        read = check.typing().constructor_written(read)?;
    }
    let (shape, forced) = check.typing().shape(read)?;
    // A value of a record that is no constructor is read as the
    // constructor at its fields (`language/theory.md`, Eta).
    if !plain
        && !written_with_constructor(&mut check.checker.rules, read)?
        && let Some(node) = eta(check, reader, forced, type_)?
    {
        return Ok(node);
    }
    if let Some(arguments) = shape.tuple()
        && let Some(node) = tuple_node(check, reader, forced, type_, arguments)?
    {
        return Ok(node);
    }
    if let Some(neutral) = shape.neutral()
        && let Some(node) = field_node(check, reader, neutral, forced, type_)?
    {
        return Ok(node);
    }
    if let Some(node) = call_node(check, reader, forced, type_)? {
        return Ok(node);
    }
    if let Some(local) = shape.local() {
        let read = reader.locals.get(&local).cloned().unwrap_or_default();
        for node in read {
            if check
                .asking()
                .converts_with_parts_open(reader.nodes[node.0 as usize].type_, type_)?
            {
                return Ok(node);
            }
        }
        let node = leaf(reader, forced, type_);
        reader.locals.entry(local).or_default().push(node);
        return Ok(node);
    }
    other_leaf(&mut check.asking(), reader, forced, type_)
}

/// Whether a value is a tuple or a constructor at its arguments, as it
/// stands.
// tidy(decides shape): decided equality: whether a value is written as a tuple or a constructor, as
// it stands
pub(super) fn written_with_constructor(
    rules: &mut luminus_rules::Check<'_>,
    value: Value,
) -> Stopping<bool> {
    Ok(match rules.typing().shape(value)?.0 {
        Shape::Tuple(_) => true,
        Shape::Rigid(mentioned, _) | Shape::Constructed(mentioned, _) => {
            let declaration = match mentioned.block {
                Some(block) => block.declaration(mentioned.member),
                None => rules.writer().declaration(mentioned.member),
            };
            declaration
                .and_then(luminus_rules::terms::Declaration::constructor)
                .is_some()
        }
        Shape::Sort(..)
        | Shape::FunctionType
        | Shape::Function
        | Shape::TupleType
        | Shape::Local(_)
        | Shape::Unknown { .. }
        | Shape::Neutral(_)
        | Shape::Literal(_) => false,
    })
}

/// The node of a call as it stands, its arguments interned: none where
/// the value is no call the closure reads by its head.
// tidy(decides shape): decided equality: a term as written, before it is opened, interned by its
// head
fn call_node(
    check: &mut Searching<'_, '_>,
    reader: &mut Reader,
    forced: Value,
    type_: Value,
) -> Stopping<Option<Node>> {
    let shape = check.typing().shape(forced)?.0;
    let applied = match shape.member_applied() {
        Some((mentioned, arguments)) => Some((mentioned.block, mentioned.member, arguments)),
        None => {
            if let Some(neutral) = shape.neutral() {
                called(&check.checker.rules, neutral)
                    .or(without_body(&mut check.checker.rules, neutral)?)
                    .map(|(block, member, arguments)| (block, member, Some(arguments)))
            } else {
                None
            }
        }
    };
    if let Some((block, member, arguments)) = applied {
        let values = match arguments {
            Some(arguments) => (0..arguments.count())
                .map(|position| {
                    check
                        .checker
                        .rules
                        .converting()
                        .argument_at(arguments, position)
                })
                .collect::<Result<Vec<_>, _>>()?,
            None => Vec::new(),
        };
        if let Some(callee_type) = check.checker.rules.writing().head_type(forced)?
            && let Some(head) = head_of(check, reader, (block, member), callee_type, type_)?
            && reader.closure.head_form(head).positions.len() == values.len()
        {
            let mut nodes = Vec::with_capacity(values.len());
            if !values.is_empty() {
                let mut telescope = check.checker.rules.converting().telescope(callee_type)?;
                for &argument in &values {
                    let argument_type = check.checker.rules.converting().parameter(&telescope)?;
                    nodes.push(intern(check, reader, argument, argument_type)?);
                    luminus_checker_asking::unify::give_fitted(
                        &mut check.asking(),
                        &mut telescope,
                        argument,
                    )?;
                }
            }
            let node = reader.closure.apply(head, &nodes);
            if node.0 as usize == reader.nodes.len() {
                reader.nodes.push(Read {
                    value: forced,
                    type_,
                    callee: Some(callee_type),
                });
            }
            return Ok(Some(node));
        }
    }
    Ok(None)
}

/// The leaf of a value that is no variable: one with a leaf of its type
/// it converts with.
// tidy(decides converts_with_parts_open): decided equality reads a goal: one leaf for values that
// convert
fn other_leaf(
    check: &mut Asking<'_, '_>,
    reader: &mut Reader,
    value: Value,
    type_: Value,
) -> Stopping<Node> {
    for at in 0..reader.others.len() {
        let other = reader.others[at];
        let read = &reader.nodes[other.0 as usize];
        let (other_value, other_type) = (read.value, read.type_);
        if check.asking().converts_with_parts_open(other_type, type_)?
            && check
                .asking()
                .converts_with_parts_open(other_value, value)?
        {
            return Ok(other);
        }
    }
    let node = leaf(reader, value, type_);
    reader.others.push(node);
    Ok(node)
}

/// A member with no body at its arguments, as `natural(x)` of an
/// `external`: a head the closure reads as any call that does not
/// unfold. None for any other neutral.
// tidy(decides shape): decided equality: the member at the head of a call that waits
fn without_body<'s>(
    rules: &mut luminus_rules::Check<'s>,
    neutral: luminus_rules::Neutral,
) -> Stopping<Option<Call<'s>>> {
    let shape = rules.neutral(neutral);
    let (Some(member), Some(arguments), None) = (
        shape.head.member(),
        shape.elimination.and_then(EliminationShape::arguments),
        shape.of,
    ) else {
        return Ok(None);
    };
    let Some((mentioned, None)) = rules.typing().shape(member)?.0.member_applied() else {
        return Ok(None);
    };
    Ok(Some((mentioned.block, mentioned.member, arguments)))
}

/// A value computed as far as it goes, a call opened one step at a time,
/// and a call that is stuck by a rule of computation on it, as conversion
/// steps it (`Check::rule_read`): where what a call opens to is stuck, the
/// last call met, as it stands,
/// whose arguments are then read (`language/proofs.md`, Decided
/// arithmetic, Terms: a stuck call is an atom), read as written
/// (`Check::read_through`). The rules with a condition are matched at
/// this value too (`conditional.rs`, `steps`): it is the one the closure
/// interns.
// tidy(decides unfold): a value computed a call at a time, to the last call it is stuck at: no goal
// tidy(decides shape): decided equality: a value computed as far as it goes, a literal or a
// variable
// tidy(as_it_stands): decided equality's reading of a value as far as it computes: it stops at an
// unknown, an atom of the decided theory, and the proof it proposes the rules check
fn computed(check: &mut Asking<'_, '_>, value: Value) -> Stopping<Value> {
    let mut at = check.checker.rules.converting().read_through(value)?;
    let mut last_call = None;
    let mut operation = None;
    loop {
        match at.as_it_stands() {
            ValueForm::Neutral(neutral) if called(&check.checker.rules, neutral).is_some() => {
                last_call = Some(at);
                if operation.is_none()
                    && check.checker.rules.converting().is_number_operation(at)?
                {
                    operation = Some(at);
                }
                // A call that is stuck is read by a rule of computation on
                // it before it is opened, as conversion reads it.
                if let Some(next) = check.checker.rules.converting().rule_read(at)? {
                    at = check.checker.rules.converting().read_through(next)?;
                    continue;
                }
                match check.typing().unfold(neutral)? {
                    Some(next) if check.checker.rules.converting().force(next)? != at => {
                        at = check.checker.rules.converting().force(next)?
                    }
                    _ => break,
                }
            }
            ValueForm::Neutral(neutral) => {
                // One step, so that a call it opens to is met; a step that
                // gives the same stuck value again is none.
                if let Some(next) = check.typing().unfold(neutral)? {
                    let next = check.checker.rules.converting().force(next)?;
                    if !same_stuck(check.checker, at, next)? {
                        at = next;
                        continue;
                    }
                }
                let weak = check.checker.rules.converting().weak_head(at)?;
                if weak == at {
                    break;
                }
                at = weak;
            }
            ValueForm::Local(local) => {
                // A binding is its value.
                if let Some(next) = check.checker.rules.converting().local_value(local) {
                    at = check.checker.rules.converting().read_through(next)?;
                    continue;
                }
                let weak = check.checker.rules.converting().weak_head(at)?;
                if weak == at {
                    break;
                }
                at = weak;
            }
            // A call of a declared member is read by a rule of
            // computation on its head, as conversion reads it.
            ValueForm::Rigid(_) | ValueForm::Constructed(_) => {
                let weak = check.checker.rules.converting().weak_head(at)?;
                if weak == at {
                    break;
                }
                at = weak;
            }
            ValueForm::Sort(..)
            | ValueForm::FunctionType(_)
            | ValueForm::Function(_)
            | ValueForm::TupleType(_)
            | ValueForm::Tuple(_)
            | ValueForm::Unknown(_)
            | ValueForm::Suspended(_)
            | ValueForm::Over(_)
            | ValueForm::Literal(_) => break,
        }
    }
    Ok(match (at.as_it_stands(), last_call, operation) {
        // A number the arithmetic reads by its operation, as `p + q` of a
        // fraction type, is not read as what it opens to: it stays the
        // call, a number the arithmetic is told of (`language/proofs.md`,
        // Two procedures: a number inside a term is named first, as Nelson
        // and Oppen purify a term). One that computes to a closed number
        // or to a variable is that.
        (_, _, Some(operation))
            if {
                let shape = check.typing().shape(at)?.0;
                shape.literal().is_none() && shape.local().is_none()
            } =>
        {
            operation
        }
        (ValueForm::Neutral(_), Some(call), _) => call,
        _ => at,
    })
}

/// Whether a value a step gave is the stuck value it was given, made
/// again: one head, one elimination of one kind, of one value.
fn same_stuck(check: &Checker<'_>, before: Value, after: Value) -> Stopping<bool> {
    if before == after {
        return Ok(true);
    }
    // Two values compared by their form, as made.
    let (Some(before), Some(after)) = (
        before.as_it_stands_or_fault()?.neutral(),
        after.as_it_stands_or_fault()?.neutral(),
    ) else {
        return Ok(false);
    };
    let (one, other) = (check.rules.neutral(before), check.rules.neutral(after));
    let heads = match (one.head, other.head) {
        (HeadShape::Local(one), HeadShape::Local(other)) => one == other,
        (HeadShape::Definition(one), HeadShape::Definition(other)) => {
            one.member == other.member
                && one.block.map(std::sync::Arc::as_ptr) == other.block.map(std::sync::Arc::as_ptr)
        }
        _ => false,
    };
    Ok(heads
        && one.of == other.of
        && std::mem::discriminant(&one.elimination) == std::mem::discriminant(&other.elimination)
        && match (one.elimination, other.elimination) {
            (Some(EliminationShape::Case(..)), Some(EliminationShape::Case(..))) | (None, None) => {
                true
            }
            (Some(EliminationShape::Project(one)), Some(EliminationShape::Project(other))) => {
                one == other
            }
            (
                Some(EliminationShape::Address(_, luminus_rules::Addressed::Field(one))),
                Some(EliminationShape::Address(_, luminus_rules::Addressed::Field(other))),
            ) => one == other,
            _ => false,
        })
}

/// A value of a tuple type or of a `type` of one constructor that is not
/// written with it, read as that constructor at its fields, as `Equal`
/// reads it (`language/theory.md`, Equality, and Eta): the node of the
/// constructor's value. None for a value of any other type, of a
/// proposition, or of a record the reading is already inside, which
/// reaches itself through its fields.
fn eta<'s>(
    check: &mut Searching<'_, 's>,
    reader: &mut Reader,
    value: Value,
    type_: Value,
) -> Stopping<Option<Node>> {
    // A `type` of one constructor with an index is read so too, as
    // `Equal` reads it, whatever indices the constructor refines: its node
    // is read at the indices of its type (`head_of`).
    let fields = match check.checker.rules.fields(type_)? {
        Some(fields) => fields,
        None if check.typing().constructors_split(type_)? == Some(1) => {
            match check
                .typing()
                .fields_at_constructor(type_, ConstructorNumber::ONLY)?
            {
                Some(fields) => fields,
                None => return Ok(None),
            }
        }
        None => return Ok(None),
    };
    if check.checker.rules.converting().is_proposition(type_)? {
        return Ok(None);
    }
    let mut values = Vec::with_capacity(fields.count);
    for field in 0..fields.count {
        let Some(projected) = check
            .checker
            .rules
            .field_of(value, field as u32)
            .refused_as_none()?
        else {
            return Ok(None);
        };
        values.push(projected);
    }
    if fields.of_tuple {
        let Some(head) = tuple_head(check, reader, type_, fields.count)? else {
            return Ok(None);
        };
        let mut nodes = Vec::with_capacity(values.len());
        if let Some(mut telescope) = fields.telescope {
            for &field in &values {
                let field_type = check.checker.rules.converting().parameter(&telescope)?;
                nodes.push(intern(check, reader, field, field_type)?);
                luminus_checker_asking::unify::give_fitted(
                    &mut check.asking(),
                    &mut telescope,
                    field,
                )?;
            }
        }
        let node = reader.closure.apply(head, &nodes);
        if node.0 as usize == reader.nodes.len() {
            reader.nodes.push(Read {
                value,
                type_,
                callee: Some(type_),
            });
        }
        return Ok(Some(node));
    }
    let Some((former, _)) = luminus_checker_asking::shapes::called(
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::AsItStands,
        type_,
    )?
    else {
        return Ok(None);
    };
    let key = (
        former
            .block
            .map_or(0, |block| std::sync::Arc::as_ptr(block) as usize),
        former.member,
    );
    if reader.expanding.contains(&key) {
        reader.cuts += 1;
        return Ok(None);
    }
    let Some(built) = luminus_checker_asking::unify::constructor_fields(
        &mut check.asking(),
        type_,
        ConstructorNumber::ONLY,
        &values,
    )
    .refused_as_none()?
    .flatten()
    .and_then(|at| at.value) else {
        return Ok(None);
    };
    reader.expanding.push(key);
    let node = intern(check, reader, built, type_);
    reader.expanding.pop();
    let node = node?;
    // The node stands for the value as it was met, which converts with
    // the constructor at its fields.
    if reader.closure.applied(node).is_some() {
        reader.nodes[node.0 as usize].value = value;
    }
    Ok(Some(node))
}

/// The node of a tuple written out: the head of the tuples of its type
/// at the nodes of its fields. None where its type is no tuple type.
fn tuple_node<'s>(
    check: &mut Searching<'_, 's>,
    reader: &mut Reader,
    value: Value,
    type_: Value,
    arguments: luminus_rules::Arguments,
) -> Stopping<Option<Node>> {
    let Some(fields) = check.checker.rules.fields(type_)? else {
        return Ok(None);
    };
    if !fields.of_tuple || fields.count != arguments.count() as usize {
        return Ok(None);
    }
    let Some(head) = tuple_head(check, reader, type_, fields.count)? else {
        return Ok(None);
    };
    let mut nodes = Vec::with_capacity(fields.count);
    if let Some(mut telescope) = fields.telescope {
        for position in 0..fields.count {
            let field = check
                .checker
                .rules
                .converting()
                .argument_at(arguments, position as u32)?;
            let field_type = check.checker.rules.converting().parameter(&telescope)?;
            nodes.push(intern(check, reader, field, field_type)?);
            luminus_checker_asking::unify::give_fitted(&mut check.asking(), &mut telescope, field)?;
        }
    }
    let node = reader.closure.apply(head, &nodes);
    if node.0 as usize == reader.nodes.len() {
        reader.nodes.push(Read {
            value,
            type_,
            callee: Some(type_),
        });
    }
    Ok(Some(node))
}

/// The node of a list of cells seen as an array: the head of lists
/// seen at its array type applied to the node of the list, read at the
/// list's own type. So an equation of two lists is one of the arrays
/// they are, which an equation at `List(Content(T))` alone says nothing
/// of, and the value of the node is the array as written, which a proof
/// writes back where the array is asked. None for any other value, or
/// where the run has no `equal_contents_give_equal_arrays`.
// tidy(decides converts_with_parts_open): decided equality reads a goal: one head for each array
// type
fn seen_node<'s>(
    check: &mut Searching<'_, 's>,
    reader: &mut Reader,
    value: Value,
    type_: Value,
) -> Stopping<Option<Node>> {
    let Some(list) = check.typing().list_seen_as_array(value)? else {
        return Ok(None);
    };
    if check
        .checker
        .members
        .offered(Role::EqualContentsGiveEqualArrays)
        .is_none()
    {
        return Ok(None);
    }
    let Some(array) =
        luminus_checker_asking::library::array_type(&mut check.asking().checker.rules, type_)?
    else {
        return Ok(None);
    };
    let Some(list_type) = check.typing().type_of_value(list)? else {
        return Ok(None);
    };
    let mut head = None;
    for &(other, made) in &reader.seen {
        if check.asking().converts_with_parts_open(other, type_)? {
            head = Some(made);
            break;
        }
    }
    let head = match head {
        Some(head) => head,
        None => {
            let head = reader.closure.head(HeadForm {
                positions: vec![Position::Compared { number: false }],
                constructor: None,
            });
            debug_assert_eq!(head.0 as usize, reader.callees.len());
            reader.callees.push(Callee {
                kind: Calls::Seen {
                    element: array.held,
                    count: array.length,
                },
                parameters: 0,
                dependents: vec![Vec::new()],
            });
            reader.seen.push((type_, head));
            head
        }
    };
    let inner = intern(check, reader, list, list_type)?;
    let node = reader.closure.apply(head, &[inner]);
    if node.0 as usize == reader.nodes.len() {
        let value = check.checker.rules.converting().force(value)?;
        reader.nodes.push(Read {
            value,
            type_,
            callee: None,
        });
    }
    Ok(Some(node))
}

/// The head of the tuples of a tuple type: a constructor of one case,
/// which takes apart each field whose type reads no other, its positions
/// read as a constructor's are (`classified`), none fixed. One head for
/// types that convert.
// tidy(decides converts_with_parts_open): decided equality reads a goal: one head for each tuple
// type
fn tuple_head(
    check: &mut Searching<'_, '_>,
    reader: &mut Reader,
    type_: Value,
    count: usize,
) -> Stopping<Option<Head>> {
    for &(other, head) in &reader.tuples {
        if check.asking().converts_with_parts_open(other, type_)? {
            return Ok(Some(head));
        }
    }
    let Some(fields) = check.checker.rules.fields(type_)? else {
        return Ok(None);
    };
    let mut types = Vec::with_capacity(count);
    let mut locals = Vec::with_capacity(count);
    if let Some(mut telescope) = fields.telescope {
        for _ in 0..count {
            types.push(check.checker.rules.converting().parameter(&telescope)?);
            locals.push(check.checker.rules.converting().bind(&mut telescope)?);
        }
    }
    // A tuple's result reads none of its fields: none is fixed.
    let (positions, dependents) = classified(check, (&types, &locals), &vec![false; count])?;
    let mut taken_apart = Vec::with_capacity(count);
    for position in 0..count {
        taken_apart.push(!check.checker.rules.converting().names_any_through(
            types[position],
            &locals[..position],
            &[],
        )?);
    }
    let of = reader.formers.len() as u32 + reader.tuples.len() as u32 + (1 << 30);
    let head = reader.closure.head(HeadForm {
        positions,
        constructor: Some(Constructor {
            of,
            number: ConstructorNumber::ONLY,
            fields: vec![true; count],
            taken_apart,
        }),
    });
    debug_assert_eq!(head.0 as usize, reader.callees.len());
    reader.callees.push(Callee {
        kind: Calls::Tuple,
        parameters: 0,
        dependents,
    });
    reader.tuples.push((type_, head));
    Ok(Some(head))
}

/// The node of a field of a value that waits: the head of that field of
/// its type applied to the node of the value as it stands
/// (`language/proofs.md`, Decided equality: a field is the function that
/// takes it). None for a neutral that is no field, or a field of a value
/// whose type is not found.
// tidy(decides type_of_waiting): the record type a projection reads
fn field_node<'s>(
    check: &mut Searching<'_, 's>,
    reader: &mut Reader,
    neutral: luminus_rules::Neutral,
    value: Value,
    type_: Value,
) -> Stopping<Option<Node>> {
    let shape = check.checker.rules.neutral(neutral);
    let Some(field) = shape.elimination.and_then(EliminationShape::projection) else {
        return Ok(None);
    };
    let subject = match (shape.of, shape.head) {
        (Some(of), _) => Value::neutral(of),
        (None, HeadShape::Local(local)) => Value::local(local),
        (None, HeadShape::Member(member)) => member,
        _ => return Ok(None),
    };
    let Some(subject_type) = check.checker.rules.converting().type_of_waiting(subject)? else {
        return Ok(None);
    };
    let Some(head) = field_head(check, reader, field, subject_type)? else {
        return Ok(None);
    };
    let subject = intern_plain(check, reader, subject, subject_type)?;
    let node = reader.closure.apply(head, &[subject]);
    if node.0 as usize == reader.nodes.len() {
        reader.nodes.push(Read {
            value,
            type_,
            callee: Some(subject_type),
        });
    }
    Ok(Some(node))
}

/// The head of a field of a record type: one argument, compared where the
/// field's type reads no field before it, so that it does not read the
/// value. One head for types that convert.
// tidy(decides converts_with_parts_open): decided equality reads a goal: one head for each field
fn field_head(
    check: &mut Searching<'_, '_>,
    reader: &mut Reader,
    field: u32,
    type_: Value,
) -> Stopping<Option<Head>> {
    for &(number, other, head) in &reader.fields {
        if number == field && check.asking().converts_with_parts_open(other, type_)? {
            return Ok(Some(head));
        }
    }
    let Some(fields) = check.checker.rules.fields(type_)? else {
        return Ok(None);
    };
    let Some(mut telescope) = fields.telescope else {
        return Ok(None);
    };
    // The parameters of a constructor are given already: the binders left
    // are its fields.
    let mut locals = Vec::new();
    let mut reads_value = false;
    for at in 0..fields.count {
        let binder_type = check.checker.rules.converting().parameter(&telescope)?;
        if at == field as usize {
            reads_value =
                check
                    .checker
                    .rules
                    .converting()
                    .names_any_through(binder_type, &locals, &[])?;
            break;
        }
        locals.push(check.checker.rules.converting().bind(&mut telescope)?);
    }
    let position = if reads_value {
        Position::Fixed
    } else {
        Position::Compared { number: false }
    };
    let head = reader.closure.head(HeadForm {
        positions: vec![position],
        constructor: None,
    });
    debug_assert_eq!(head.0 as usize, reader.callees.len());
    reader.callees.push(Callee {
        kind: Calls::Field(field),
        parameters: 0,
        dependents: vec![Vec::new()],
    });
    reader.fields.push((field, type_, head));
    Ok(Some(head))
}

fn leaf(reader: &mut Reader, value: Value, type_: Value) -> Node {
    let node = reader.closure.leaf();
    debug_assert_eq!(node.0 as usize, reader.nodes.len());
    reader.nodes.push(Read {
        value,
        type_,
        callee: None,
    });
    node
}

/// The head of a member, read off its type once: none where it is no
/// head the closure reads, whose calls are then leaves. A constructor of
/// a `type` with an index has a head for each run of indices of the
/// type `of` its node is read at, as CIC^obs reads such a type by
/// Fordism (`language/theory.md`, Two applications of one `type`): its
/// indices are fixed by the head, so its fields are compared as those of
/// a record are, and two values of one type meet where their fields do.
fn head_of<'s>(
    check: &mut Searching<'_, 's>,
    reader: &mut Reader,
    (block, member): (
        Option<&'s std::sync::Arc<luminus_rules::terms::Block>>,
        Member,
    ),
    type_: Value,
    of: Value,
) -> Stopping<Option<Head>> {
    let address = block.map_or(0, |block| std::sync::Arc::as_ptr(block) as usize);
    let declaration = match block {
        Some(block) => block.declaration(member),
        None => check.checker.rules.writer().declaration(member),
    };
    let indices = match declaration {
        Some(luminus_rules::terms::Declaration::Constructor { former, .. }) => {
            let former_declaration = match block {
                Some(block) => block.declaration(former),
                None => check.checker.rules.writer().declaration(former),
            };
            match former_declaration {
                Some(luminus_rules::terms::Declaration::Former { parameters, .. }) => {
                    indices_read(check, reader, (block, former), parameters as usize, of)?
                }
                _ => Vec::new(),
            }
        }
        _ => Vec::new(),
    };
    let indexed = !indices.is_empty();
    if let Some(&(_, head)) = reader
        .heads
        .get(&(address, member))
        .and_then(|heads| heads.iter().find(|(read_at, _)| *read_at == indices))
    {
        return Ok(head);
    }
    let import = match block {
        Some(block) => check.checker.rules.import(block, member),
        None => Import::Own(member),
    };
    let head = match declaration {
        Some(declaration) => read_head(
            check,
            reader,
            (import, block, (address, member)),
            declaration,
            type_,
            indexed,
        )?,
        None => None,
    };
    reader
        .heads
        .entry((address, member))
        .or_default()
        .push((indices, head));
    Ok(head)
}

/// The nodes of the indices of a type of the former `former`, each read
/// at its type: the arguments of the former past its parameters. None for
/// a type with no index, and for one whose weak head shows not that
/// former applied, whose constructors are then read with the fields their
/// result reads fixed. O(the indices).
fn indices_read(
    check: &mut Searching<'_, '_>,
    reader: &mut Reader,
    (block, former): (Option<&std::sync::Arc<luminus_rules::terms::Block>>, Member),
    parameters: usize,
    of: Value,
) -> Stopping<Vec<Node>> {
    let of = check.checker.rules.converting().weak_head(of)?;
    let Some((mentioned, Some(arguments))) = luminus_checker_asking::shapes::called(
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::AsItStands,
        of,
    )?
    else {
        return Ok(Vec::new());
    };
    let address = |block: Option<&std::sync::Arc<luminus_rules::terms::Block>>| {
        block.map(std::sync::Arc::as_ptr)
    };
    if mentioned.member != former
        || address(mentioned.block) != address(block)
        || arguments.count() as usize <= parameters
    {
        return Ok(Vec::new());
    }
    let Some(former_type) = check.checker.rules.writing().head_type(of)? else {
        return Ok(Vec::new());
    };
    let mut telescope = check.checker.rules.converting().telescope(former_type)?;
    let mut nodes = Vec::with_capacity(arguments.count() as usize - parameters);
    for position in 0..arguments.count() {
        let argument = check
            .checker
            .rules
            .converting()
            .argument_at(arguments, position)?;
        let type_ = check.checker.rules.converting().parameter(&telescope)?;
        if position as usize >= parameters {
            nodes.push(intern(check, reader, argument, type_)?);
        }
        luminus_checker_asking::unify::give_fitted(&mut check.asking(), &mut telescope, argument)?;
    }
    Ok(nodes)
}

/// How congruence reads each binder of a head, the binders `fixed` fixed:
/// one that later binders read is compared, and those are its
/// dependents, which a congruence takes with it; a proposition is
/// skipped, whatever it reads, since two proofs of one proposition are
/// one; and a binder whose type reads earlier ones that are not fixed is
/// a cast position, where the argument of one call is cast to the type
/// of the other's (`language/theory.md`, the field whose type mentions
/// earlier fields). With each binder, the later ones whose types read
/// it. The one reading of the positions of a head, a member's, a
/// constructor's or a tuple's. O(the binders squared), each a reading of
/// a type.
fn classified(
    check: &mut Searching<'_, '_>,
    (types, locals): (&[Value], &[luminus_rules::Local]),
    fixed: &[bool],
) -> Stopping<(Vec<Position>, Vec<Vec<usize>>)> {
    let mut positions = Vec::with_capacity(types.len());
    let mut dependents = vec![Vec::new(); types.len()];
    let mut reads = vec![Vec::new(); types.len()];
    for position in 0..types.len() {
        for later in position + 1..types.len() {
            if check.checker.rules.converting().names_any_through(
                types[later],
                &[locals[position]],
                &[],
            )? {
                dependents[position].push(later);
                if !fixed[position] {
                    reads[later].push(position as u32);
                }
            }
        }
    }
    for position in 0..types.len() {
        let proposition = check
            .checker
            .rules
            .converting()
            .is_proposition(types[position])?;
        positions.push(if fixed[position] {
            Position::Fixed
        } else if proposition {
            Position::Skipped
        } else if !reads[position].is_empty() {
            Position::Cast {
                reads: std::mem::take(&mut reads[position]),
            }
        } else {
            let number = is_asked_of_the_arithmetic(&mut check.asking(), types[position])?;
            Position::Compared { number }
        });
    }
    Ok((positions, dependents))
}

fn read_head<'s>(
    check: &mut Searching<'_, 's>,
    reader: &mut Reader,
    (import, block, key): (
        Import,
        Option<&'s std::sync::Arc<luminus_rules::terms::Block>>,
        (usize, Member),
    ),
    declaration: luminus_rules::terms::Declaration,
    type_: Value,
    indexed: bool,
) -> Stopping<Option<Head>> {
    let mut types = Vec::new();
    let mut locals = Vec::new();
    let mut result = type_;
    if check
        .checker
        .rules
        .converting()
        .settled_head(type_)?
        .function_type()
        .is_some()
    {
        let mut telescope = check.checker.rules.converting().telescope(type_)?;
        for _ in 0..telescope.count() {
            types.push(check.checker.rules.converting().parameter(&telescope)?);
            locals.push(check.checker.rules.converting().bind(&mut telescope)?);
        }
        result = check.checker.rules.converting().result(&telescope)?;
    }
    // A constructor: its type, its number and how many of its binders are
    // the parameters of its type.
    let constructor = match declaration.constructor() {
        Some((_, former, number, _)) => {
            let former_declaration = match block {
                Some(block) => block.declaration(former),
                None => check.checker.rules.writer().declaration(former),
            };
            let Some((_, count, _)) =
                former_declaration.and_then(luminus_rules::terms::Declaration::former)
            else {
                return Ok(None);
            };
            Some((former, number, (count as usize).min(types.len())))
        }
        None => None,
    };
    // A binder the result reads is fixed: of a constructor read at the
    // indices of its type, the parameters of its type alone, since the
    // indices its result reads are those its head holds (`head_of`). Where
    // the type its node is read at shows no index, as one that waits, the
    // fields its result reads stay fixed, so no two values at two indices
    // meet.
    let mut fixed = Vec::with_capacity(types.len());
    for (position, &local) in locals.iter().enumerate() {
        fixed.push(match constructor {
            Some((_, _, parameters)) if indexed => position < parameters,
            _ => check
                .checker
                .rules
                .converting()
                .names_any_through(result, &[local], &[])?,
        });
    }
    let (positions, dependents) = classified(check, (&types, &locals), &fixed)?;
    let parameters = constructor.map_or(0, |(_, _, count)| count);
    let mut kind = Calls::Member(import);
    // How two values of its type are one, as the rows of `Equal` read
    // them (`Check::values_at`): a constructor of a proposition is a
    // member to the closure, which neither takes it apart nor tells it
    // from another, since every two proofs are one.
    let values = match constructor {
        Some(_) => match check.checker.rules.converting().values_at(result)? {
            Some(luminus_rules::ValuesAt::Former(values)) => Some(values),
            Some(luminus_rules::ValuesAt::One) | None => None,
        },
        None => None,
    };
    let constructor = match (constructor, values) {
        (Some((former, number, _)), Some(values)) => {
            let former_key = (key.0, former);
            let next = reader.formers.len() as u32;
            let of = *reader.formers.entry(former_key).or_insert(next);
            // The congruence of two values of a constructor is the row of
            // their equality where the row is the tuple of their fields:
            // not of a quotient, whose classes are one by its relation.
            let by_constructors = values.by_constructors().is_some();
            if by_constructors {
                kind = Calls::Constructor { import, indexed };
            }
            let fields: Vec<bool> = (0..types.len()).map(|at| at >= parameters).collect();
            let mut taken_apart = Vec::with_capacity(types.len());
            for at in 0..types.len() {
                let apart = by_constructors
                    && at >= parameters
                    && !check.checker.rules.converting().names_any_through(
                        types[at],
                        &locals[parameters..at],
                        &[],
                    )?;
                taken_apart.push(apart);
            }
            Some(Constructor {
                of,
                number,
                fields,
                taken_apart,
            })
        }
        (Some(_) | None, _) => None,
    };
    let head = reader.closure.head(HeadForm {
        positions,
        constructor,
    });
    debug_assert_eq!(head.0 as usize, reader.callees.len());
    reader.callees.push(Callee {
        kind,
        parameters,
        dependents,
    });
    Ok(Some(head))
}

/// The arguments of `left` at its cast positions where `right` has
/// others, each cast to the type of `right`'s there and read, with its
/// position: as the node of what the cast computes to, or where it waits
/// on a call, as the call at the arguments the second type shows
/// (`cast_of_call`). None where a cast waits on anything else: a cast
/// holds its proof as a term, and the node of one that waits would hold
/// none.
pub(super) fn arguments_cast(
    check: &mut Searching<'_, '_>,
    reader: &mut Reader,
    left: Node,
    right: Node,
) -> Stopping<Option<Vec<(u32, CastNode)>>> {
    let (head, left_arguments) = reader.closure.applied(left).expect("a call");
    let (_, right_arguments) = reader.closure.applied(right).expect("a call");
    let (left_arguments, right_arguments) = (left_arguments.to_vec(), right_arguments.to_vec());
    let positions = reader.closure.head_form(head).positions.clone();
    let (Some(left_callee), Some(right_callee)) = (
        reader.nodes[left.0 as usize].callee,
        reader.nodes[right.0 as usize].callee,
    ) else {
        return Ok(None);
    };
    let value_of = |reader: &Reader, at: Node| reader.nodes[at.0 as usize].value;
    let mut from = check.checker.rules.converting().telescope(left_callee)?;
    let mut to = check.checker.rules.converting().telescope(right_callee)?;
    let mut casts = Vec::new();
    for (position, kind) in positions.iter().enumerate() {
        let (one, other) = (left_arguments[position], right_arguments[position]);
        let (from_type, to_type) = (
            check.checker.rules.converting().parameter(&from)?,
            check.checker.rules.converting().parameter(&to)?,
        );
        if matches!(kind, Position::Cast { .. }) && one != other {
            let cast = match check.checker.rules.converting().cast_opened(
                from_type,
                to_type,
                value_of(reader, one),
            )? {
                Some(value) => CastNode::Computed(intern(check, reader, value, to_type)?),
                None => match cast_of_call(check, reader, one, to_type)? {
                    Some(call) => CastNode::Call(call),
                    None => return Ok(None),
                },
            };
            casts.push((position as u32, cast));
        }
        luminus_checker_asking::unify::give_fitted(
            &mut check.asking(),
            &mut from,
            value_of(reader, one),
        )?;
        luminus_checker_asking::unify::give_fitted(
            &mut check.asking(),
            &mut to,
            value_of(reader, other),
        )?;
    }
    Ok(Some(casts))
}

/// What a call of a member cast to the type `to` is read as where the
/// cast waits (`language/proofs.md`, Decided equality: `cast(R(a), R(b),
/// e, f(a))` and `f(b)` are equal where `a` and `b` are): the same call
/// at the arguments `to` holds where its result's type, as written, holds
/// a binder no later binder reads; the closure makes the cast that call
/// where it makes the arguments that differ one (`CastNode::Call`). None
/// where the value is no call of a member, or `to` is no such type at
/// any arguments there. O(the parts of the result's type that name those
/// binders), and one comparison of the call's type with `to`.
// tidy(decides converts_with_parts_open): decided equality reads a goal: the call a cast is read as,
// against the type it is cast to
fn cast_of_call(
    check: &mut Searching<'_, '_>,
    reader: &mut Reader,
    of: Node,
    to: Value,
) -> Stopping<Option<Node>> {
    let Some((head, arguments)) = reader.closure.applied(of) else {
        return Ok(None);
    };
    let arguments = arguments.to_vec();
    let Calls::Member(import) = reader.callees[head.0 as usize].kind else {
        return Ok(None);
    };
    let Some(callee) = reader.nodes[of.0 as usize].callee else {
        return Ok(None);
    };
    let positions = reader.closure.head_form(head).positions.clone();
    // The result's type over a new variable at each such binder.
    let mut telescope = check.checker.rules.converting().telescope(callee)?;
    let mut opened = Vec::new();
    let mut values = Vec::with_capacity(arguments.len());
    for (position, kind) in positions.iter().enumerate() {
        let mut value = reader.nodes[arguments[position].0 as usize].value;
        if matches!(kind, Position::Fixed)
            && reader.callees[head.0 as usize].dependents[position].is_empty()
        {
            let type_ = check.checker.rules.converting().parameter(&telescope)?;
            let variable = check.checker.rules.writing().proof_binder(type_);
            opened.push((position, variable));
            value = Value::local(variable);
        }
        values.push(value);
        luminus_checker_asking::unify::give_fitted(&mut check.asking(), &mut telescope, value)?;
    }
    let result = check.checker.rules.converting().result(&telescope)?;
    let variables: Vec<Local> = opened.iter().map(|&(_, variable)| variable).collect();
    let mut found = vec![None; opened.len()];
    if !shown(check, (result, to), &variables, &mut found)? {
        return Ok(None);
    }
    for (&(position, _), found) in opened.iter().zip(found) {
        values[position] = match found {
            Some(value) => value,
            None => reader.nodes[arguments[position].0 as usize].value,
        };
    }
    let (value, type_) = luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(import),
        &values,
    )?;
    if !check.asking().converts_with_parts_open(type_, to)? {
        return Ok(None);
    }
    let call = intern(check, reader, value, to)?;
    Ok(match reader.closure.applied(call) {
        Some((at, _)) if at == head && call != of => Some(call),
        Some(_) | None => None,
    })
}

/// Whether `target` is `pattern`, a type written over `variables`, as
/// written, where `pattern` names one: each part of `pattern` that names
/// one is an application of as many arguments as `target`'s there, read
/// at its weak head where it is no application as it stands, and the
/// value at each variable's place is read into `found`. A part that
/// names none is not compared: whoever reads `found` compares the whole.
/// O(the parts of `pattern` that name a variable).
// tidy(ends): each pair is a part of the one before
// tidy(decides shape): decided equality reads a goal: a type as written, against the variables of
// another
fn shown(
    check: &mut Searching<'_, '_>,
    (pattern, target): (Value, Value),
    variables: &[Local],
    found: &mut [Option<Value>],
) -> Stopping<bool> {
    let mut work = vec![(pattern, target)];
    while let Some((pattern, target)) = work.pop() {
        if let Some(local) = check.typing().shape(pattern)?.0.local()
            && let Some(at) = variables.iter().position(|&variable| variable == local)
        {
            found[at].get_or_insert(target);
            continue;
        }
        if !check
            .checker
            .rules
            .converting()
            .names_any_through(pattern, variables, &[])?
        {
            continue;
        }
        let target = match check.typing().application(target)? {
            Some(_) => target,
            None => check.checker.rules.converting().weak_head(target)?,
        };
        let (Some((function, given)), Some((asked_function, asked))) = (
            check.typing().application(pattern)?,
            check.typing().application(target)?,
        ) else {
            return Ok(false);
        };
        if given.len() != asked.len() {
            return Ok(false);
        }
        work.push((function, asked_function));
        work.extend(given.into_iter().zip(asked));
    }
    Ok(true)
}

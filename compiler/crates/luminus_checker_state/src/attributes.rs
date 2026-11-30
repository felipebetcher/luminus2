//! The attributes of a top-level statement (`language/syntax.md`,
//! Attributes), read in one place against one table.
//!
//! Each attribute is a row of `TABLE`: its name, the shape of its
//! arguments, the place it stands and what reads it, as rustc holds its
//! built-in attributes (`rustc_feature::builtin_attrs`, a template of the
//! arguments of each, checked against the item it stands on by
//! `rustc_passes::check_attr`). A name that is no row is LUS1014. An
//! attribute with other arguments, out of its place, or written twice,
//! is LUS1015.
//!
//! The place is checked in two halves, each where what it reads is
//! known. `read` checks what the form of the statement shows: a
//! definition or an `external`, a definition of a `function` with a body
//! or of a `type`, a file under the root `std`. `placed` checks what the
//! admissions answers of the type (`Check::declared_class`): a function that
//! runs, a declaration that gives a sort, and the binders of type a sort
//! that `polarity` names. That a `type` needs a tag is checked where its
//! constructors are known (`luminus_checker`, `definition.rs`, `type_definition`).
//!
//! What is read of each. `tag(W)` gives a `type` the tag shape with a
//! tag of the bytes of `W`: the former states it (`Declaration::Former`)
//! and `layout` reads it (`luminus_rules`, `layout.rs`). `inline(...)`
//! and `rarely_called` say how code is made, and there is no backend;
//! `polarity` gives the polarity of each binder it names to the
//! declaration of the former (`Declaration::External`), which the walk
//! of a type reads; a binder named twice, or past `Polarities::BINDERS`,
//! is LUS1015. `budget(n)` multiplies each budget of the run for the
//! definition: the checker spends `n` times each from the attribute on,
//! and the block states `n` on what the statement defines, which the
//! admissions reads. `role(name)` names the role the declaration plays
//! (`language/library.md`, Roles), and a name that is no role is LUS1015;
//! whether the declaration has the role's shape is checked once it is
//! declared (`luminus_checker`, `definition.rs`, `state_role`). `instance` puts the
//! declaration in the table of instances at its slot, which its type
//! gives once it is declared (`luminus_checker`, `definition.rs`, `state_instance`).
//! `depth(binder)` names the binder whose value is the level a declared
//! former reaches, which the declaration states beside its polarities
//! (`Declaration::External`) and the reach of a type reads
//! (`luminus_rules`, `judgment.rs`). `unfolds_only_when_closed` is stated
//! on the member the statement defines, before its body is walked
//! (`luminus_checker`, `definition.rs`, `defining`), so every comparison reads it as the
//! admissions's does. `log` names binders of a former, each with the value of
//! the monoid its index grows by, which `luminus_checker_asking`, `log_entries.rs` writes and the
//! block states on the former once it is declared (`Stated::logs`); a
//! name that is no binder of it, or one named twice, is LUS1015.
//! `operation_on_values` stands before an `external` whose type the rules
//! find a function that runs and takes and gives no value used once
//! (`operation_on_values_fits`), and the declaration states it
//! (`Declaration::External`), which the atomic region reads
//! (`luminus_count`, `replay/region.rs`); elsewhere it is LUS1015.
//!
//! The attributes before a forward declaration are the definition's
//! (`language/syntax.md`, Attributes): they are read at the declaration,
//! against what the definition's form shows, and what they read there
//! (`instance` from the declaration on) is read there; what they carry to
//! the definition (`Ahead`: which were written, the budget, the tag) is
//! read where it is walked, and one written again before it is written
//! twice.
//!
//! Time: O(the attributes and their arguments), and the binders of the
//! type where `polarity` or `depth` names some.

use std::num::NonZeroU64;

use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_rules::Declared;
use luminus_rules::terms::{Kind, Polarities, Polarity, TagWidth};
use luminus_syntax::{Children, Expression, Node, Statement, Token};

use crate::checker::{
    Answered as _, Checker, Reading as _, Stop, Stopping, node as at_node, token as at_token,
};
use luminus_names::marks::{Marking, marking};
use luminus_names::role_table::Role;

/// One attribute of `language/syntax.md`, Attributes.
struct Entry {
    name: &'static str,
    arguments: Shape,
    place: Place,
    /// What reads the attribute once its arguments and place fit.
    reading: Reading,
    /// The attribute as written and where it stands, for LUS1015.
    says: &'static str,
}

/// What reads an attribute.
#[derive(Clone, Copy)]
enum Reading {
    /// How code is made: the definition must be a function that runs,
    /// which `placed` checks.
    Code,
    /// The bytes of the tag of a `type`.
    Tag,
    /// The factor of each budget of the run.
    Budget,
    /// The role the declaration plays.
    Role,
    /// The polarity of each binder of a declared former.
    Polarity,
    /// The binder whose value is the level a declared former reaches.
    Depth,
    /// The instance the table gives at its slot.
    Instance,
    /// The definition unfolds only on closed arguments.
    OnlyWhenClosed,
    /// The declared function is a machine operation on values.
    OnValues,
    /// The indices of a former that are logs, each with its monoid.
    Log,
}

/// The arguments an attribute takes.
#[derive(Clone, Copy)]
enum Shape {
    None,
    /// One name of these.
    OneOf(&'static [&'static str]),
    /// One number above zero.
    AboveZero,
    /// One name.
    Name,
    /// `name = value`, one or more, each value a name of these.
    ByName(&'static [&'static str]),
    /// `name = value`, one or more, each value any expression.
    ByNameAny,
}

/// Where an attribute stands.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Place {
    /// A definition of a `function` with a body that runs.
    RunningFunction,
    /// The same, or an `external` of a function that runs.
    RunningFunctionOrExternal,
    /// A definition of a `type`.
    Type,
    /// Any definition.
    Definition,
    /// Any definition or `external`.
    DefinitionOrExternal,
    /// A definition or an `external` in a file under the root `std`.
    Library,
    /// An `external` in a file under the root `std`.
    LibraryExternal,
    /// A definition of a `function`.
    Function,
    /// An `external` that gives a sort.
    Sort,
    /// A former: an `external` that gives a sort, or a `type`.
    Former,
}

const TABLE: &[Entry] = &[
    Entry {
        name: "inline",
        arguments: Shape::OneOf(&["always", "never"]),
        place: Place::RunningFunction,
        reading: Reading::Code,
        says: "`inline(always)` and `inline(never)` stand before a definition of a `function` with a body that runs",
    },
    Entry {
        name: "rarely_called",
        arguments: Shape::None,
        place: Place::RunningFunctionOrExternal,
        reading: Reading::Code,
        says: "`rarely_called` takes no arguments and stands before a definition of a `function` with a body that runs, or an `external` of a function that runs",
    },
    Entry {
        name: "tag",
        arguments: Shape::OneOf(&["u8", "u16", "u32", "u64"]),
        place: Place::Type,
        reading: Reading::Tag,
        says: "`tag(W)` stands before a `type` that needs a tag and is not `ghost` or `tracked`, with `W` one of `u8`, `u16`, `u32` and `u64` that holds the number of its last constructor",
    },
    Entry {
        name: "budget",
        arguments: Shape::AboveZero,
        place: Place::Definition,
        reading: Reading::Budget,
        says: "`budget(n)`, `n` a number above zero, stands before a definition",
    },
    Entry {
        name: "role",
        arguments: Shape::Name,
        place: Place::Library,
        reading: Reading::Role,
        says: "`role(name)` stands before a definition or an `external` in a file under the root `std`",
    },
    Entry {
        name: "operation_on_values",
        arguments: Shape::None,
        place: Place::LibraryExternal,
        reading: Reading::OnValues,
        says: "`operation_on_values` takes no arguments and stands before an `external` of a function that runs, in a file under the root `std`, whose type takes and gives no value used once: no token and no access",
    },
    Entry {
        name: "instance",
        arguments: Shape::None,
        place: Place::DefinitionOrExternal,
        reading: Reading::Instance,
        says: "`instance` takes no arguments and stands before a definition or an `external` of an instance",
    },
    Entry {
        name: "unfolds_only_when_closed",
        arguments: Shape::None,
        place: Place::Function,
        reading: Reading::OnlyWhenClosed,
        says: "`unfolds_only_when_closed` takes no arguments and stands before a definition of a `function`",
    },
    Entry {
        name: "polarity",
        arguments: Shape::ByName(&["contained", "positive", "negative", "unused"]),
        place: Place::Sort,
        reading: Reading::Polarity,
        says: "`polarity(T = p, ...)`, each `p` one of `contained`, `positive`, `negative` and `unused`, stands before an `external` that gives a sort, and names binders of it whose type is a sort",
    },
    Entry {
        name: "depth",
        arguments: Shape::Name,
        place: Place::Sort,
        reading: Reading::Depth,
        says: "`depth(binder)` stands before an `external` that gives a sort, and names a binder of it",
    },
    Entry {
        name: "log",
        arguments: Shape::ByNameAny,
        place: Place::Former,
        reading: Reading::Log,
        says: "`log(binder = monoid, ...)` stands before a former: an `external` that gives a sort, or a `type`",
    },
];

/// What a statement is, as far as its form shows.
#[derive(Clone, Copy)]
pub enum Target {
    /// A definition, and whether its value is a `function` with a body, a
    /// lambda included, or a `type`.
    Definition {
        function: bool,
        type_: bool,
    },
    External,
}

impl Target {
    /// The target a definition of the value `value` is.
    pub fn definition(statement: Statement<'_>, value: Node) -> Self {
        let form = match marking(statement, value) {
            Marking::Kind(_, operand) | Marking::Type(_, operand) => operand,
            _ => value,
        };
        match statement.expression(form) {
            Expression::Function { body: Some(_), .. } | Expression::Lambda { .. } => {
                Self::Definition {
                    function: true,
                    type_: false,
                }
            }
            Expression::Type { .. } => Self::Definition {
                function: false,
                type_: true,
            },
            _ => Self::Definition {
                function: false,
                type_: false,
            },
        }
    }
}

/// What the attributes of a statement say, read against the table.
/// What the attributes before a forward declaration carry to the
/// definition it declares (`language/syntax.md`, Attributes): which
/// were written, so one written again before the definition is written
/// twice, and what each reads where the definition is walked.
#[derive(Clone, Copy, Default, Debug)]
pub struct Ahead {
    /// The rows of `TABLE` written, one bit each.
    written: u16,
    budget: Option<NonZeroU64>,
    only_when_closed: bool,
    /// The width `tag(W)` fixes.
    pub tag: Option<TagWidth>,
}

impl Ahead {
    fn has(self, row: usize) -> bool {
        self.written & (1 << row) != 0
    }
}

/// The definition of a forward declaration is walked with what the
/// attributes of the declaration read there: its budget, and whether it
/// unfolds only on closed arguments.
pub fn carried(check: &mut Checker<'_>, ahead: Ahead) {
    if let Some(factor) = ahead.budget {
        check.state.of_statement.budget = Some(factor);
        let limits = check.state.admissions.limits().times(factor.get());
        check.within(limits);
    }
    if ahead.only_when_closed {
        check.state.of_statement.only_when_closed = true;
    }
}

#[derive(Default)]
pub struct Attributes {
    /// The width of the tag `tag(W)` fixes, and where it is written.
    pub tag: Option<(TagWidth, Node)>,
    /// The attribute that asks a function that runs.
    runs: Option<Node>,
    /// `polarity(...)`, and each binder it names with the polarity it
    /// states.
    polarity: Option<(Node, Vec<(Token, Polarity)>)>,
    /// `depth(binder)`, and the name of the binder.
    depth: Option<(Node, Token)>,
    /// The role `role(name)` says the declaration plays, and where it is
    /// written.
    pub role: Option<(Role, Node)>,
    /// `instance`, where it is written.
    pub instance: Option<Node>,
    /// `operation_on_values`, where it is written.
    on_values: Option<Node>,
    /// `log(binder = monoid, ...)`, and each binder named with the value
    /// of its monoid, which `logs_declared::declared` reads once the former
    /// is declared.
    pub log: Option<(Node, Vec<(Token, Node)>)>,
    /// What they carry to a definition, where they stand before its
    /// forward declaration.
    pub ahead: Ahead,
}

/// The attributes of a statement, checked against the table and against
/// what the form of the statement shows; `before` is what the forward
/// declaration of a definition wrote, so an attribute written there and
/// here is written twice.
pub fn read(
    check: &mut Checker<'_>,
    attributes: Option<Children<'_>>,
    target: Target,
    before: Ahead,
) -> Stopping<Attributes> {
    let statement = check.state.statement;
    let mut read = Attributes::default();
    let mut seen: Vec<&'static str> = Vec::new();
    for node in attributes.into_iter().flatten() {
        let attribute = statement.attribute(node);
        let name = statement.token_text(attribute.name);
        let Some(row) = TABLE.iter().position(|entry| entry.name == name) else {
            return Err(unknown(check, attribute.name));
        };
        let entry = &TABLE[row];
        if before.has(row) {
            return Err(check.state.error_found_by(
                Code::AttributeDoesNotFit,
                "syntax.md#definitions",
                at_node(node),
                Message::new(
                    "an attribute is written once: this one stands before the forward declaration too",
                ),
            ));
        }
        read.ahead.written |= 1 << row;
        if seen.contains(&entry.name) {
            return Err(check.state.error_found_by(
                Code::AttributeDoesNotFit,
                "syntax.md#definitions",
                at_node(node),
                Message::new("an attribute is written once"),
            ));
        }
        seen.push(entry.name);
        let arguments: Vec<Node> = attribute.arguments.collect();
        let Some(argument) = shaped(statement, entry.arguments, &arguments) else {
            return Err(misplaced(check, entry, node));
        };
        let library = check.state.names.header().library;
        let stands = match (entry.place, target) {
            (Place::RunningFunction | Place::Function, Target::Definition { function, .. }) => {
                function
            }
            (Place::RunningFunctionOrExternal, Target::Definition { function, .. }) => function,
            (
                Place::RunningFunctionOrExternal
                | Place::DefinitionOrExternal
                | Place::Sort
                | Place::Former,
                Target::External,
            ) => true,
            (Place::Type | Place::Former, Target::Definition { type_, .. }) => type_,
            (Place::Definition | Place::DefinitionOrExternal, Target::Definition { .. }) => true,
            (Place::Library, _) => library,
            (Place::LibraryExternal, Target::External) => library,
            _ => false,
        };
        if !stands {
            return Err(misplaced(check, entry, node));
        }
        match entry.reading {
            Reading::Log => {
                let logs = arguments
                    .iter()
                    .filter_map(|&argument| {
                        let entry = statement.entry(argument);
                        entry.name.map(|name| (name, entry.value))
                    })
                    .collect();
                read.log = Some((node, logs));
            }
            Reading::Code => read.runs = Some(node),
            Reading::OnValues => read.on_values = Some(node),
            Reading::Instance => read.instance = Some(node),
            Reading::Depth => {
                let entry = statement.entry(arguments[0]);
                let Expression::Name(binder) = statement.expression(entry.value) else {
                    unreachable!("the argument of `depth` is a name")
                };
                read.depth = Some((node, binder));
            }
            Reading::OnlyWhenClosed => {
                check.state.of_statement.only_when_closed = true;
                read.ahead.only_when_closed = true;
            }
            Reading::Tag => {
                let width = match argument {
                    Argument::Name("u8") => TagWidth::U8,
                    Argument::Name("u16") => TagWidth::U16,
                    Argument::Name("u32") => TagWidth::U32,
                    _ => TagWidth::U64,
                };
                read.tag = Some((width, node));
                read.ahead.tag = Some(width);
            }
            Reading::Role => {
                let Argument::Name(text) = argument else {
                    unreachable!("the argument of `role` is a name")
                };
                let Some(role) = Role::of_name(text) else {
                    return Err(check.state.error_found_by(
                        Code::AttributeDoesNotFit,
                        "library.md#roles",
                        at_node(node),
                        Message::new("no role is named `{name}`")
                            .with("name", Named::Text(text.to_owned())),
                    ));
                };
                let run = &check.state;
                let here = run
                    .names
                    .header()
                    .role_module
                    .map(|module| (module, run.statement_index));
                let first = run.program.roles.declaration(role);
                if first != here {
                    let module = first.map_or("", |(module, _)| run.program.roles.name(module));
                    return Err(check.state.error_found_by(
                        Code::NameDefinedTwice,
                        "library.md#roles",
                        at_node(node),
                        Message::new(
                            "the role `{role}` is declared twice: the declaration of `{module}` before this one plays it",
                        )
                        .with("role", Named::Text(text.to_owned()))
                        .with("module", Named::Text(module.to_owned())),
                    ));
                }
                read.role = Some((role, node));
            }
            Reading::Polarity => {
                let named = arguments
                    .iter()
                    .filter_map(|&argument| {
                        let entry = statement.entry(argument);
                        let Expression::Name(value) = statement.expression(entry.value) else {
                            return None;
                        };
                        let polarity = match statement.token_text(value) {
                            "contained" => Polarity::Contained,
                            "positive" => Polarity::Positive,
                            "negative" => Polarity::Negative,
                            _ => Polarity::Unused,
                        };
                        Some((entry.name?, polarity))
                    })
                    .collect();
                read.polarity = Some((node, named));
            }
            // `budget(n)`: the rest of the statement is checked within `n`
            // times each budget of the run, and the block states `n` on
            // what the statement defines (`luminus_checker`, `definition.rs`, `check_block`).
            Reading::Budget => {
                let Argument::Number(factor) = argument else {
                    unreachable!("the argument of `budget` is a number")
                };
                check.state.of_statement.budget = Some(factor);
                let limits = check.state.admissions.limits().times(factor.get());
                check.within(limits);
                read.ahead.budget = Some(factor);
            }
        }
    }
    Ok(read)
}

/// What the attributes ask of the type of what they stand before, now
/// that the admissions has said what it is: its kind, whether it gives a
/// sort, and the names of its binders, which `polarity` and `depth` name.
/// The answer is the polarity of each binder, which only a former
/// declared with `polarity` states, the binder `depth` names, whose
/// type admission checks (`luminus_rules`, `admit.rs`), and whether the
/// declaration is a machine operation on values, whose type the rules
/// judge (`operation_on_values_fits`).
pub fn placed(
    check: &mut Checker<'_>,
    attributes: &Attributes,
    (declared, type_): (&Declared, Option<luminus_rules::Value>),
) -> Stopping<(Polarities, Option<u8>, bool)> {
    if let Some(node) = attributes.runs
        && *declared != Declared::Function(Kind::Runs)
    {
        return Err(misplaced(check, entry_of(check, node), node));
    }
    if let Some(node) = attributes.on_values {
        let fits = match type_ {
            Some(type_) => check.operation_on_values_fits(type_)?,
            None => false,
        };
        if !fits {
            return Err(misplaced(check, entry_of(check, node), node));
        }
    }
    let on_values = attributes.on_values.is_some();
    let statement = check.state.statement;
    // A log stands before a former: a declaration that gives a sort.
    if let Some((node, _)) = attributes.log
        && !matches!(declared, Declared::Sort { .. })
    {
        return Err(misplaced(check, entry_of(check, node), node));
    }
    let binders: &[(Option<String>, bool)] = match declared {
        Declared::Sort { binders, .. } => binders,
        _ => &[],
    };
    let depth = match attributes.depth {
        Some((node, name)) => {
            let text = statement.token_text(name);
            let position = binders
                .iter()
                .position(|(binder, _)| binder.as_deref() == Some(text))
                .and_then(|position| u8::try_from(position).answer());
            // The binder is of the `Natural` or of the bound of a mask.
            let of_depth = match (position, type_) {
                (Some(position), Some(type_)) => check
                    .depth_binder(type_, &[], position)
                    .refused_as_none()?
                    .is_some(),
                _ => false,
            };
            match position {
                Some(position) if of_depth => Some(position),
                _ => return Err(misplaced(check, entry_of(check, node), node)),
            }
        }
        None => None,
    };
    let Some((node, named)) = &attributes.polarity else {
        return Ok((Polarities::MIXED, depth, on_values));
    };
    let mut polarities = Some(Polarities::MIXED);
    let mut stated: Vec<usize> = Vec::new();
    for &(name, polarity) in named {
        let text = statement.token_text(name);
        let position = binders
            .iter()
            .position(|(binder, sort)| *sort && binder.as_deref() == Some(text));
        // A binder named twice, or past those a polarity can be stated of,
        // does not fit either.
        polarities = match position {
            Some(position) if !stated.contains(&position) => {
                stated.push(position);
                polarities.and_then(|polarities| polarities.with(position as u32, polarity))
            }
            _ => None,
        };
    }
    let polarities = polarities.ok_or_else(|| misplaced(check, entry_of(check, *node), *node))?;
    Ok((polarities, depth, on_values))
}

/// An argument as its shape reads it.
#[derive(Clone, Copy)]
enum Argument<'s> {
    Name(&'s str),
    /// A number above zero, or the most a word holds where it is more.
    Number(NonZeroU64),
    Other,
}

/// The arguments, where they have the shape: the one name where the
/// shape is one name.
fn shaped<'s>(statement: Statement<'s>, shape: Shape, arguments: &[Node]) -> Option<Argument<'s>> {
    let entries: Vec<_> = arguments
        .iter()
        .map(|&node| statement.entry(node))
        .collect();
    let name = |node: Node| match statement.expression(node) {
        Expression::Name(token) => Some(statement.token_text(token)),
        _ => None,
    };
    let one_of = |node: Node, names: &[&str]| name(node).is_some_and(|text| names.contains(&text));
    match shape {
        Shape::None => entries.is_empty().then_some(Argument::Other),
        Shape::OneOf(names) => match entries[..] {
            [entry] if entry.name.is_none() && one_of(entry.value, names) => {
                name(entry.value).map(Argument::Name)
            }
            _ => None,
        },
        Shape::AboveZero => match entries[..] {
            [entry] if entry.name.is_none() => match statement.expression(entry.value) {
                Expression::Number(token) => {
                    let (negative, magnitude) =
                        luminus_syntax::number_value(statement.token_text(token));
                    let number = luminus_structures::natural::to_word(&magnitude);
                    let number = NonZeroU64::new(number.unwrap_or(u64::MAX));
                    number.filter(|_| !negative).map(Argument::Number)
                }
                _ => None,
            },
            _ => None,
        },
        Shape::Name => match entries[..] {
            [entry] if entry.name.is_none() => name(entry.value).map(Argument::Name),
            _ => None,
        },
        Shape::ByName(values) => (!entries.is_empty()
            && entries
                .iter()
                .all(|entry| entry.name.is_some() && one_of(entry.value, values)))
        .then_some(Argument::Other),
        Shape::ByNameAny => (!entries.is_empty()
            && entries.iter().all(|entry| entry.name.is_some()))
        .then_some(Argument::Other),
    }
}

/// The row of the attribute at `node`.
fn entry_of(check: &Checker<'_>, node: Node) -> &'static Entry {
    let statement = check.state.statement;
    let name = statement.token_text(statement.attribute(node).name);
    TABLE
        .iter()
        .find(|entry| entry.name == name)
        .expect("an attribute read is in the table")
}

/// LUS1014 at the name of an attribute that is no row of the table.
fn unknown(check: &mut Checker<'_>, name: Token) -> Stop {
    let names: Vec<String> = TABLE
        .iter()
        .map(|entry| format!("`{}`", entry.name))
        .collect();
    check.state.error(
        Code::UnknownAttribute,
        at_token(name),
        Message::new("this is no attribute: the attributes are {names}")
            .with("names", Named::Text(names.join(", "))),
    )
}

/// LUS1015 at an attribute: where it stands and what it takes.
fn misplaced(check: &mut Checker<'_>, entry: &Entry, node: Node) -> Stop {
    check.state.error_found_by(
        Code::AttributeDoesNotFit,
        "syntax.md#definitions",
        at_node(node),
        Message::new(entry.says),
    )
}

/// LUS1015 at an attribute whose arguments the declaration it stands
/// before does not fit, once that is read: a `tag(W)` whose `type` needs
/// no tag, is `ghost` or `tracked`, or has a last constructor `W` does not
/// hold, and a `log` that names no binder of the former, or one twice.
pub fn does_not_fit(check: &mut Checker<'_>, node: Node) -> Stop {
    misplaced(check, entry_of(check, node), node)
}

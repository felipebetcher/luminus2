//! The attributes of a top-level statement (`language/syntax.md`,
//! Attributes), read in one place against one table.
//!
//! Each attribute is a row of `TABLE`: its name, the shape of its
//! arguments and the place it stands, as rustc holds its built-in
//! attributes (`rustc_feature::builtin_attrs`, a template of the
//! arguments of each, checked against the item it stands on by
//! `rustc_passes::check_attr`). A name that is no row is LUS1014. An
//! attribute with other arguments, out of its place, written twice, or
//! `inline` beside `noinline`, is LUS1015.
//!
//! The place is checked in two halves, each where what it reads is
//! known. `read` checks what the form of the statement shows: a
//! definition or an `external`, a definition of a `function` with a body
//! or of a `type`, a file under the root `std`. `placed` checks what the
//! kernel answers of the type (`Check::declared_class`): a function that
//! runs, a declaration that gives a sort, and the binders of type a sort
//! that `polarity` names. That a `type` needs a tag is checked where its
//! constructors are known (`definition.rs`, `type_definition`).
//!
//! What is read of each. `tagged(W)` gives a `type` the tag shape with a
//! tag of the bytes of `W`: the former states it (`Declaration::Former`)
//! and `layout` reads it (`luminus_kernel`, `layout.rs`). `inline`,
//! `noinline` and `cold` say how code is made, and there is no backend;
//! `budget(n)` multiplies the budgets of the run, which is not read yet;
//! `polarity` is how the walk of a type reads a former, which is not read
//! yet: every declared former is read as positive in each binder. Each of
//! these is checked and changes nothing else. `role`, `instance`,
//! `unfold_closed`, `property`, `reaches` and `log` are checked by the
//! form of the statement and their arguments, and are then not read yet
//! (LUS9003).
//!
//! Time: O(the attributes and their arguments), and the binders of the
//! type where `polarity` names some.

use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_kernel::Declared;
use luminus_syntax::{BinderForm, Children, Expression, Node, Statement, Token};
use luminus_terms::Kind;

use crate::elaboration::{Ck, Elab, Stop, node as at_node, token as at_token};
use crate::marks::{Marking, marking};

/// One attribute of `language/syntax.md`, Attributes.
struct Entry {
    name: &'static str,
    arguments: Shape,
    place: Place,
    /// Whether the compiler reads what the attribute says.
    read: bool,
    /// The attribute as written and where it stands, for LUS1015.
    says: &'static str,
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
    /// One name of these or more.
    NamesOf(&'static [&'static str]),
    /// `name = value`, one or more, each value a name of these.
    ByName(&'static [&'static str]),
    /// `log(binder, operation, grows, unit = lemma, associative = lemma)`,
    /// `grows` one of `front` and `back`.
    Log,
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
    /// A definition or an `external` in a file under the root `std`.
    Library,
    /// A definition of a `function`.
    Function,
    /// An `external` that gives a sort.
    Sort,
    /// An `external` of a former of class `tracked`.
    TrackedFormer,
}

const TABLE: &[Entry] = &[
    Entry {
        name: "inline",
        arguments: Shape::None,
        place: Place::RunningFunction,
        read: true,
        says: "`inline` takes no arguments and stands before a definition of a `function` with a body that runs",
    },
    Entry {
        name: "noinline",
        arguments: Shape::None,
        place: Place::RunningFunction,
        read: true,
        says: "`noinline` takes no arguments and stands before a definition of a `function` with a body that runs",
    },
    Entry {
        name: "cold",
        arguments: Shape::None,
        place: Place::RunningFunctionOrExternal,
        read: true,
        says: "`cold` takes no arguments and stands before a definition of a `function` with a body that runs, or an `external` of a function that runs",
    },
    Entry {
        name: "tagged",
        arguments: Shape::OneOf(&["u8", "u16", "u32", "u64"]),
        place: Place::Type,
        read: true,
        says: "`tagged(W)` stands before a `type` that needs a tag and is not `ghost` or `tracked`, with `W` one of `u8`, `u16`, `u32` and `u64` that holds the number of its last constructor",
    },
    Entry {
        name: "budget",
        arguments: Shape::AboveZero,
        place: Place::Definition,
        read: true,
        says: "`budget(n)`, `n` a number above zero, stands before a definition",
    },
    Entry {
        name: "role",
        arguments: Shape::Name,
        place: Place::Library,
        read: false,
        says: "`role(name)` stands before a definition or an `external` in a file under the root `std`",
    },
    Entry {
        name: "instance",
        arguments: Shape::None,
        place: Place::Definition,
        read: false,
        says: "`instance` takes no arguments and stands before a definition of an instance",
    },
    Entry {
        name: "unfold_closed",
        arguments: Shape::None,
        place: Place::Function,
        read: false,
        says: "`unfold_closed` takes no arguments and stands before a definition of a `function`",
    },
    Entry {
        name: "polarity",
        arguments: Shape::ByName(&["strict", "positive", "negative", "unused"]),
        place: Place::Sort,
        read: true,
        says: "`polarity(T = p, ...)`, each `p` one of `strict`, `positive`, `negative` and `unused`, stands before an `external` that gives a sort, and names binders of it whose type is a sort",
    },
    Entry {
        name: "property",
        arguments: Shape::NamesOf(&["objective", "of_thread", "one_value", "plain"]),
        place: Place::Sort,
        read: false,
        says: "`property(p, ...)`, each `p` one of `objective`, `of_thread`, `one_value` and `plain`, stands before an `external` that gives a sort",
    },
    Entry {
        name: "reaches",
        arguments: Shape::Name,
        place: Place::Sort,
        read: false,
        says: "`reaches(binder)` stands before an `external` that gives a sort",
    },
    Entry {
        name: "log",
        arguments: Shape::Log,
        place: Place::TrackedFormer,
        read: false,
        says: "`log(binder, operation, grows, unit = lemma, associative = lemma)`, `grows` one of `front` and `back`, stands before an `external` of a former of class `tracked`",
    },
];

/// What a statement is, as far as its form shows.
#[derive(Clone, Copy)]
pub(crate) enum Target {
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
    pub(crate) fn definition(statement: Statement<'_>, value: Node) -> Self {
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
#[derive(Default)]
pub(crate) struct Attributes {
    /// The bytes of the tag `tagged(W)` fixes, and where it is written.
    pub(crate) tag: Option<(u8, Node)>,
    /// The attribute that asks a function that runs.
    runs: Option<Node>,
    /// `polarity(...)`, and each binder it names.
    polarity: Option<(Node, Vec<Token>)>,
}

/// The attributes of a statement, checked against the table and against
/// what the form of the statement shows.
pub(crate) fn read(
    check: &mut Ck<'_>,
    attributes: Option<Children<'_>>,
    target: Target,
) -> Elab<Attributes> {
    let statement = check.run().statement;
    let mut read = Attributes::default();
    let mut seen: Vec<&'static str> = Vec::new();
    for node in attributes.into_iter().flatten() {
        let attribute = statement.attribute(node);
        let name = statement.token_text(attribute.name);
        let Some(entry) = TABLE.iter().find(|entry| entry.name == name) else {
            return Err(unknown(check, attribute.name));
        };
        let other = match entry.name {
            "inline" => Some("noinline"),
            "noinline" => Some("inline"),
            _ => None,
        };
        if seen.contains(&entry.name) || other.is_some_and(|other| seen.contains(&other)) {
            return Err(check.run_mut().error(
                Code::AttributeDoesNotFit,
                at_node(node),
                Message::new(
                    "an attribute is written once, and `inline` and `noinline` are not written together",
                ),
            ));
        }
        seen.push(entry.name);
        let arguments: Vec<Node> = attribute.arguments.collect();
        let Some(argument) = shaped(statement, entry.arguments, &arguments) else {
            return Err(misplaced(check, entry, node));
        };
        let library = check.run().names.header.knows;
        let stands = match (entry.place, target) {
            (Place::RunningFunction | Place::Function, Target::Definition { function, .. }) => {
                function
            }
            (Place::RunningFunctionOrExternal, Target::Definition { function, .. }) => function,
            (
                Place::RunningFunctionOrExternal | Place::Sort | Place::TrackedFormer,
                Target::External,
            ) => true,
            (Place::Type, Target::Definition { type_, .. }) => type_,
            (Place::Definition, Target::Definition { .. }) => true,
            (Place::Library, _) => library,
            _ => false,
        };
        if !stands {
            return Err(misplaced(check, entry, node));
        }
        if !entry.read {
            return Err(crate::expression::not_read(
                check,
                node,
                "what this attribute says",
            ));
        }
        match entry.place {
            Place::RunningFunction | Place::RunningFunctionOrExternal => read.runs = Some(node),
            Place::Type => {
                let bytes = match argument {
                    Argument::Name("u8") => 1,
                    Argument::Name("u16") => 2,
                    Argument::Name("u32") => 4,
                    _ => 8,
                };
                read.tag = Some((bytes, node));
            }
            Place::Sort => {
                let named = arguments
                    .iter()
                    .filter_map(|&argument| statement.entry(argument).name)
                    .collect();
                read.polarity = Some((node, named));
            }
            _ => {}
        }
    }
    Ok(read)
}

/// What the attributes ask of the type of what they stand before, now
/// that the kernel has said what it is. `declared_type` is the type as
/// written, whose binders `polarity` names.
pub(crate) fn placed(
    check: &mut Ck<'_>,
    attributes: &Attributes,
    declared: &Declared,
    declared_type: Option<Node>,
) -> Elab<()> {
    if let Some(node) = attributes.runs
        && *declared != Declared::Function(Kind::Runs)
    {
        return Err(misplaced(check, entry_of(check, node), node));
    }
    if let Some((node, named)) = &attributes.polarity {
        let Declared::Sort { sorts, .. } = declared else {
            return Err(misplaced(check, entry_of(check, *node), *node));
        };
        let statement = check.run().statement;
        let binders = declared_type
            .map(|written| binder_names(statement, written))
            .unwrap_or_default();
        for &name in named {
            let text = statement.token_text(name);
            let of_a_sort = binders
                .iter()
                .position(|&binder| binder == text)
                .is_some_and(|index| sorts.get(index).copied().unwrap_or(false));
            if !of_a_sort {
                return Err(misplaced(check, entry_of(check, *node), *node));
            }
        }
    }
    Ok(())
}

/// The names of the binders of a function type as written, in order.
fn binder_names<'s>(statement: Statement<'s>, written: Node) -> Vec<&'s str> {
    let form = match marking(statement, written) {
        Marking::Kind(_, operand) => operand,
        _ => written,
    };
    let Expression::Function { binders, .. } = statement.expression(form) else {
        return Vec::new();
    };
    binders
        .map(|binder| match statement.binder(binder) {
            BinderForm::Binder { name, .. } => statement.token_text(name),
            _ => "",
        })
        .collect()
}

/// An argument as its shape reads it.
#[derive(Clone, Copy)]
enum Argument<'s> {
    Name(&'s str),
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
    let unnamed = |index: usize| entries.get(index).filter(|entry| entry.name.is_none());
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
                    (!negative && !magnitude.is_empty()).then_some(Argument::Other)
                }
                _ => None,
            },
            _ => None,
        },
        Shape::Name => match entries[..] {
            [entry] if entry.name.is_none() => name(entry.value).map(Argument::Name),
            _ => None,
        },
        Shape::NamesOf(names) => (!entries.is_empty()
            && entries
                .iter()
                .all(|entry| entry.name.is_none() && one_of(entry.value, names)))
        .then_some(Argument::Other),
        Shape::ByName(values) => (!entries.is_empty()
            && entries
                .iter()
                .all(|entry| entry.name.is_some() && one_of(entry.value, values)))
        .then_some(Argument::Other),
        Shape::Log => {
            let named = |index: usize, label: &str| {
                entries
                    .get(index)
                    .and_then(|entry| entry.name)
                    .is_some_and(|token| statement.token_text(token) == label)
            };
            (entries.len() == 5
                && unnamed(0).is_some_and(|entry| name(entry.value).is_some())
                && unnamed(1).is_some()
                && unnamed(2).is_some_and(|entry| one_of(entry.value, &["front", "back"]))
                && named(3, "unit")
                && named(4, "associative"))
            .then_some(Argument::Other)
        }
    }
}

/// The row of the attribute at `node`.
fn entry_of(check: &Ck<'_>, node: Node) -> &'static Entry {
    let statement = check.run().statement;
    let name = statement.token_text(statement.attribute(node).name);
    TABLE
        .iter()
        .find(|entry| entry.name == name)
        .expect("an attribute read is in the table")
}

/// LUS1014 at the name of an attribute that is no row of the table.
fn unknown(check: &mut Ck<'_>, name: Token) -> Stop {
    let names: Vec<String> = TABLE
        .iter()
        .map(|entry| format!("`{}`", entry.name))
        .collect();
    check.run_mut().error(
        Code::UnknownAttribute,
        at_token(name),
        Message::new("this is no attribute: the attributes are {names}")
            .with("names", Named::Text(names.join(", "))),
    )
}

/// LUS1015 at an attribute: where it stands and what it takes.
fn misplaced(check: &mut Ck<'_>, entry: &Entry, node: Node) -> Stop {
    check.run_mut().error(
        Code::AttributeDoesNotFit,
        at_node(node),
        Message::new(entry.says),
    )
}

/// LUS1015 at a `tagged(W)` whose `type` needs no tag, is `ghost` or
/// `tracked`, or has a last constructor `W` does not hold.
pub(crate) fn tag_does_not_fit(check: &mut Ck<'_>, node: Node) -> Stop {
    misplaced(check, entry_of(check, node), node)
}

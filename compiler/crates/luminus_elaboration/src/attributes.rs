//! The attributes of a top-level statement (`language/syntax.md`,
//! Attributes), read in one place against one table.
//!
//! Each attribute is a row of `TABLE`: its name, the shape of its
//! arguments and the place it stands. A name that is no row is LUS1014;
//! an attribute with other arguments, out of the place the form of its
//! statement shows, `role` outside a file under the root `std`, or
//! written twice, is LUS1015. Each fault is placed at
//! the attribute, or at the name of one that is no attribute.
//!
//! What a declaration holds of them is read here: the tag of a `type`
//! (`tag(W)`), and the polarity of each binder of a declared former and
//! the binder of its depth (`polarity`, `depth`), each binder found by its
//! name among those its type writes. What a declaration holds the checker
//! judges against its type (`declarations.rs`, `external_shape`, and the
//! tag of a former). The other rows state what no declaration holds: the
//! core checks their shape and their place, and keeps nothing of them.
//!
//! Time: O(the attributes and their arguments), and the binders of the
//! type where `polarity` or `depth` names some.

use luminus_checker::Wrong;
use luminus_syntax::{BinderForm, Children, Expression, Node, Statement, Token};
use luminus_terms::{Polarities, Polarity};

/// What the form of a statement shows of where an attribute stands.
#[derive(Clone, Copy)]
pub(crate) enum Target {
    /// A definition, and whether its value is a `function` with a body, a
    /// lambda included, or a `type`.
    Definition { function: bool, type_: bool },
    /// An `external`, with the node of its type under the mark of the
    /// name: the binders `polarity` and `depth` name are its binders.
    External { type_: Node },
}

/// What the attributes of a statement give its declaration.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub(crate) struct Read {
    /// The bytes of the tag `tag(W)` fixes.
    pub tag: Option<u8>,
    /// The polarity of each binder `polarity(...)` names.
    pub polarities: Polarities,
    /// The binder `depth(binder)` names, by its place.
    pub depth: Option<u8>,
}

/// An attribute that does not fit: what is wrong, and where.
#[derive(Clone, Copy)]
pub(crate) enum Misread {
    /// At a node of the statement.
    Node(Node, Wrong),
    /// At a token of the statement.
    Token(Token, Wrong),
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
    /// `name = value`, one or more, each value a name.
    ByNameAny,
}

/// Where an attribute stands, as the form of its statement shows it.
#[derive(Clone, Copy)]
enum Place {
    /// A definition of a `function` with a body.
    Function,
    /// The same, or an `external`.
    FunctionOrExternal,
    /// A definition of a `type`.
    Type,
    /// Any definition.
    Definition,
    /// Any definition or `external`.
    DefinitionOrExternal,
    /// Any definition or `external` in a file under the root `std`
    /// (`language/library.md`, Roles).
    LibraryDefinitionOrExternal,
    /// An `external`.
    External,
    /// A former: an `external`, or a `type`.
    Former,
}

/// What reads an attribute.
#[derive(Clone, Copy)]
enum Reading {
    /// What the declaration holds of no row: the shape and the place alone.
    Nothing,
    Tag,
    Polarity,
    Depth,
    /// Not built yet: counted apart.
    NotBuilt,
}

/// One attribute of `language/syntax.md`, Attributes.
struct Entry {
    name: &'static str,
    arguments: Shape,
    place: Place,
    reading: Reading,
}

const TABLE: &[Entry] = &[
    Entry {
        name: "inline",
        arguments: Shape::OneOf(&["always", "never"]),
        place: Place::Function,
        reading: Reading::Nothing,
    },
    Entry {
        name: "rarely_called",
        arguments: Shape::None,
        place: Place::FunctionOrExternal,
        reading: Reading::Nothing,
    },
    Entry {
        name: "tag",
        arguments: Shape::OneOf(&["u8", "u16", "u32", "u64"]),
        place: Place::Type,
        reading: Reading::Tag,
    },
    Entry {
        name: "budget",
        arguments: Shape::AboveZero,
        place: Place::Definition,
        reading: Reading::Nothing,
    },
    Entry {
        name: "role",
        arguments: Shape::Name,
        place: Place::LibraryDefinitionOrExternal,
        reading: Reading::Nothing,
    },
    Entry {
        name: "instance",
        arguments: Shape::None,
        place: Place::DefinitionOrExternal,
        reading: Reading::Nothing,
    },
    Entry {
        name: "unfolds_only_when_closed",
        arguments: Shape::None,
        place: Place::Function,
        reading: Reading::Nothing,
    },
    Entry {
        name: "polarity",
        arguments: Shape::ByName(&["contained", "positive", "negative", "unused"]),
        place: Place::External,
        reading: Reading::Polarity,
    },
    Entry {
        name: "depth",
        arguments: Shape::Name,
        place: Place::External,
        reading: Reading::Depth,
    },
    Entry {
        name: "log",
        arguments: Shape::ByNameAny,
        place: Place::Former,
        reading: Reading::NotBuilt,
    },
];

/// The node of `#[instance]` among the attributes of `statement`, a
/// definition or an `external`: whether the table of instances holds it
/// (`language/tokens.md`, The table of instances). Its shape and place
/// are `read`'s.
pub(crate) fn instance(statement: Statement<'_>) -> Option<Node> {
    let attributes = match statement.statement(statement.root()) {
        luminus_syntax::StatementForm::Definition { attributes, .. }
        | luminus_syntax::StatementForm::External { attributes, .. } => attributes,
        _ => None,
    };
    attributes
        .into_iter()
        .flatten()
        .find(|&node| statement.token_text(statement.attribute(node).name) == "instance")
}

/// The attributes `attributes` of `statement`, which the form `target`
/// shows, in a file under the root `std` where `library`: what its
/// declaration holds of them, or the first that does not fit.
pub(crate) fn read(
    statement: Statement<'_>,
    attributes: Option<Children<'_>>,
    (target, library): (Target, bool),
) -> Result<Read, Misread> {
    let mut read = Read::default();
    let mut seen: Vec<&'static str> = Vec::new();
    for node in attributes.into_iter().flatten() {
        let attribute = statement.attribute(node);
        let name = statement.token_text(attribute.name);
        let Some(entry) = TABLE.iter().find(|entry| entry.name == name) else {
            return Err(Misread::Token(attribute.name, Wrong::UnknownAttribute));
        };
        let misplaced = Misread::Node(node, Wrong::Attribute);
        if seen.contains(&entry.name) {
            return Err(misplaced);
        }
        seen.push(entry.name);
        let arguments: Vec<Node> = attribute.arguments.collect();
        let stands = match (entry.place, target) {
            (Place::Function | Place::FunctionOrExternal, Target::Definition { function, .. }) => {
                function
            }
            (Place::Type | Place::Former, Target::Definition { type_, .. }) => type_,
            (Place::Definition | Place::DefinitionOrExternal, Target::Definition { .. }) => true,
            (
                Place::FunctionOrExternal
                | Place::DefinitionOrExternal
                | Place::External
                | Place::Former,
                Target::External { .. },
            ) => true,
            (Place::LibraryDefinitionOrExternal, _) => library,
            (Place::Function | Place::Type | Place::Definition, Target::External { .. })
            | (Place::External, Target::Definition { .. }) => false,
        };
        if !stands || !shaped(statement, entry.arguments, &arguments) {
            return Err(misplaced);
        }
        let binders = match target {
            Target::External { type_ } => binder_names(statement, type_),
            Target::Definition { .. } => Vec::new(),
        };
        match entry.reading {
            Reading::Nothing => {}
            Reading::NotBuilt => {
                return Err(Misread::Node(node, Wrong::Unwritten("the attribute `log`")));
            }
            Reading::Tag => {
                read.tag = Some(match name_of(statement, arguments[0]) {
                    Some("u8") => 1,
                    Some("u16") => 2,
                    Some("u32") => 4,
                    _ => 8,
                });
            }
            Reading::Depth => {
                let position = name_of(statement, arguments[0])
                    .and_then(|name| binders.iter().position(|binder| *binder == Some(name)))
                    .and_then(|position| u8::try_from(position).ok());
                read.depth = Some(position.ok_or(misplaced)?);
            }
            // A binder named twice, or past those a polarity can be stated
            // of, does not fit either.
            Reading::Polarity => {
                let mut stated: Vec<usize> = Vec::new();
                for &argument in &arguments {
                    let entry = statement.entry(argument);
                    let polarity = match name_of(statement, argument) {
                        Some("contained") => Polarity::Contained,
                        Some("positive") => Polarity::Positive,
                        Some("negative") => Polarity::Negative,
                        _ => Polarity::Unused,
                    };
                    let named = entry.name.map(|name| statement.token_text(name));
                    let position = binders
                        .iter()
                        .position(|binder| named.is_some() && *binder == named)
                        .filter(|position| !stated.contains(position))
                        .ok_or(misplaced)?;
                    stated.push(position);
                    read.polarities = read
                        .polarities
                        .with(position as u32, polarity)
                        .ok_or(misplaced)?;
                }
            }
        }
    }
    Ok(read)
}

/// The name of each binder of the function type written at `node`, in
/// order, `...` not among them; none where `node` writes no function type.
fn binder_names<'s>(statement: Statement<'s>, node: Node) -> Vec<Option<&'s str>> {
    let Expression::Function { binders, .. } = statement.expression(node) else {
        return Vec::new();
    };
    binders
        .filter_map(|binder| match statement.binder(binder) {
            BinderForm::Binder { name, .. } | BinderForm::Given { name, .. } => {
                Some(Some(statement.token_text(name)))
            }
            BinderForm::Error => Some(None),
            BinderForm::Variadic => None,
        })
        .collect()
}

/// The name the value of the entry `entry` is, where it is one.
fn name_of<'s>(statement: Statement<'s>, entry: Node) -> Option<&'s str> {
    match statement.expression(statement.entry(entry).value) {
        Expression::Name(token) => Some(statement.token_text(token)),
        _ => None,
    }
}

/// Whether the arguments `arguments` have the shape `shape`.
fn shaped(statement: Statement<'_>, shape: Shape, arguments: &[Node]) -> bool {
    let entries: Vec<_> = arguments
        .iter()
        .map(|&node| (statement.entry(node).name, name_of(statement, node), node))
        .collect();
    let one_of =
        |name: Option<&str>, names: &[&str]| name.is_some_and(|text| names.contains(&text));
    match shape {
        Shape::None => entries.is_empty(),
        Shape::OneOf(names) => {
            matches!(entries[..], [(None, name, _)] if one_of(name, names))
        }
        Shape::Name => matches!(entries[..], [(None, Some(_), _)]),
        Shape::AboveZero => match entries[..] {
            [(None, _, node)] => match statement.expression(statement.entry(node).value) {
                Expression::Number(token) => {
                    let (negative, magnitude) =
                        luminus_syntax::number_value(statement.token_text(token));
                    !negative && magnitude.iter().any(|&word| word != 0)
                }
                _ => false,
            },
            _ => false,
        },
        Shape::ByName(values) => {
            !entries.is_empty()
                && entries
                    .iter()
                    .all(|(name, value, _)| name.is_some() && one_of(*value, values))
        }
        Shape::ByNameAny => {
            !entries.is_empty()
                && entries
                    .iter()
                    .all(|(name, value, _)| name.is_some() && value.is_some())
        }
    }
}

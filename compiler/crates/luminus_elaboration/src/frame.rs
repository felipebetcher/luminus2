//! The frame of the block in work (`scratchpad/kernel-on-machine/design.md`,
//! The block in work does not fit): what the checker reads of the block
//! besides the declarations of its members, which the try tells as facts.
//! All of it comes from the syntax, before the run:
//!
//! - **The members.** A statement that defines a `type` gives its former,
//!   then a constructor for each it writes, in the order of the text; any
//!   other definition gives one member, and so does an `external`. A
//!   forward declaration and its definition are one member, laid where
//!   the declaration stands (`language/theory.md`, Blocks); the
//!   constructors of a `type` declared ahead are laid at its definition.
//!   A statement that binds a name to what a path ends in gives no member
//!   (`paths.rs`): the frame keeps what it binds.
//! - **The clock.** A block of one statement lays it alone: a former and
//!   its constructors each at a position of its own, an `external`
//!   declared, a definition defined and its cycle closed. A block of
//!   several, a cycle of the file, lays its formers, constructors and
//!   `external`s, then declares each definition ahead, defines each, and
//!   closes their one cycle.
//! - **Termination.** The list each definition of a cycle goes down by is
//!   given by whoever makes the frame: it is found from the calls the
//!   bodies make, which the syntax does not say, and so is where it holds
//!   what may not end. So is the list of each
//!   join point of a statement that calls itself (`forms/joins.rs`), in the
//!   order of the source (`with_joins`).
//!
//! The terms the frame holds are placeholders that nothing reads: each
//! declaration is told by the try. The members of other blocks the terms
//! mention are imported by the store that grows, as they are written.
//!
//! - **The names.** The member a statement names, and each constructor of
//!   a `type` of the block by its name, are kept in maps made with the
//!   frame, so a rule finds either by one lookup.
//!
//! Time: O(the statements and the members of the block) to make, and
//! what each statement that makes no member binds (`paths.rs`); a lookup
//! O(1) expected.

use luminus_structures::{Map, Set};
use luminus_syntax::{BinderForm, Children, Expression, Node, Postfix, Statement, StatementForm};
use luminus_terms::{Block, Class, Measure, Member, TermBuilder};

use luminus_names::{Names, Program};

use crate::marks::{Marking, marking};
use crate::paths::Bound;

/// What termination states of a definition, which a search finds from
/// the calls its body makes: the list it goes down by, and where it holds
/// what may not end, as the block `from` states it, whose imports its
/// places name.
#[derive(Clone, Default)]
pub struct Stated {
    pub order: Vec<Measure>,
    pub holds: Box<[luminus_terms::Holds]>,
    pub from: Option<std::sync::Arc<Block>>,
}

impl Stated {
    /// The places it holds what may not end, each member of another block
    /// named by an import of `builder`.
    pub fn holds_in(&self, builder: &mut TermBuilder) -> Box<[luminus_terms::Holds]> {
        let Some(from) = &self.from else {
            return Box::default();
        };
        self.holds
            .iter()
            .map(|holds| {
                holds.renamed(&mut |target| match target {
                    luminus_terms::Target::Imported(import) => {
                        let (block, member) = from.imported(import);
                        builder.import(&std::sync::Arc::clone(block), member)
                    }
                    own => own,
                })
            })
            .collect()
    }
}

/// What the frame of a block holds.
pub struct Frame {
    /// What each statement that makes no member binds, by its index.
    bound: Map<u32, Bound>,
    /// The statements that give a name a statement of the block before
    /// gives, besides a definition of a name declared ahead.
    again: Set<u32>,
    /// The frame itself: the members, their clocks, the imports and the
    /// termination of each definition.
    pub block: Block,
    /// Each member, in the order of the block.
    pub members: Vec<Laid>,
    /// The member each statement names: its definition or its former.
    named: Map<u32, Member>,
    /// The constructors of each former of the block, by name; the one
    /// with no name by none.
    constructors: Map<Member, Map<Option<Box<str>>, Member>>,
    /// The list each join point of a statement that calls itself goes
    /// down by, in the order of the source, where whoever made the frame
    /// gave them.
    joins: Map<u32, Box<[Box<[u32]>]>>,
}

/// A member of the block in work, as the syntax gives it.
#[derive(Clone, Copy, Debug)]
pub struct Laid {
    /// Its statement, by its index among the statements of the file: the
    /// one that defines it, or its forward declaration where none does.
    pub statement: u32,
    /// The forward declaration before the statement that defines it,
    /// where one is written.
    pub declared: Option<u32>,
    pub kind: Laying,
}

impl Laid {
    /// Whether `statement` writes the member: the statement that defines
    /// it or its forward declaration.
    pub fn written_by(self, statement: u32) -> bool {
        self.statement == statement || self.declared == Some(statement)
    }
}

/// What a member is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Laying {
    /// A definition: its declared type and its value.
    Definition,
    /// An `external`: a declared type and no body.
    External,
    /// A `type`, the node it is written by, with as many parameters.
    Former { node: Node, parameters: u32 },
    /// The constructor `number` of `former`, written by `node`.
    Constructor {
        former: Member,
        number: u32,
        node: Node,
    },
}

/// The `type` a statement defines, where it defines one, under the mark
/// of its class or none (`marks.rs`).
#[derive(Clone, Copy)]
pub(crate) struct TypeDefined<'t> {
    /// The node of the `type`, under its mark.
    pub node: Node,
    /// The class its mark states.
    pub class: Option<Class>,
    /// Its parameters and indices, as written.
    pub binders: Option<Children<'t>>,
    /// How many of its binders, from the first, are parameters.
    pub parameters: u32,
    pub constructors: Children<'t>,
}

impl TypeDefined<'_> {
    /// Its parameters and indices, in order.
    pub(crate) fn binders(self) -> impl Iterator<Item = Node> {
        self.binders.into_iter().flatten()
    }
}

/// The `type` `statement` defines, where it defines one.
pub(crate) fn type_defined(statement: Statement<'_>) -> Option<TypeDefined<'_>> {
    let StatementForm::Definition { value, .. } = statement.statement(statement.root()) else {
        return None;
    };
    let (class, node) = match marking(statement, value) {
        Marking::Type(class, node) => (Some(class), node),
        Marking::Plain => (None, value),
        _ => return None,
    };
    let Expression::Type {
        parameters: binders,
        constructors,
        ..
    } = statement.expression(node)
    else {
        return None;
    };
    let written: Vec<Node> = binders.into_iter().flatten().collect();
    Some(TypeDefined {
        node,
        class,
        binders,
        parameters: stated_parameters(statement, &written, constructors),
        constructors,
    })
}

/// The name a statement of the top level gives the file, where it gives
/// one: a definition, a forward declaration or an `external`.
pub(crate) fn name_given(statement: Statement<'_>) -> Option<&str> {
    name_token(statement).map(|name| statement.token_text(name))
}

/// The token of the name a statement of the top level gives the file.
pub(crate) fn name_token(statement: Statement<'_>) -> Option<luminus_syntax::Token> {
    match statement.statement(statement.root()) {
        StatementForm::Definition { name, .. }
        | StatementForm::Declaration { name, .. }
        | StatementForm::External { name, .. } => Some(name),
        _ => None,
    }
}

/// How many of the binders of a `type`, `binders`, are parameters, and
/// not indices: the longest run of them, from the first, that the result
/// every constructor writes repeats as written, each by its name in its
/// place (`language/syntax.md`, Parameters and indices). A parameter with
/// a default that a result leaves out is read as repeated, and the rule of
/// a constructor refuses the result that finds another value for it. A
/// constructor that writes no result repeats them all.
///
/// Time: O(the constructors times the binders).
fn stated_parameters(
    statement: Statement<'_>,
    binders: &[Node],
    constructors: Children<'_>,
) -> u32 {
    let name = |binder: Node| match statement.binder(binder) {
        BinderForm::Binder { name, .. } | BinderForm::Given { name, .. } => {
            Some(statement.token_text(name))
        }
        BinderForm::Variadic | BinderForm::Error => None,
    };
    let has_default = |binder: Node| {
        matches!(
            statement.binder(binder),
            BinderForm::Binder {
                default: Some(_),
                ..
            } | BinderForm::Given {
                default: Some(_),
                ..
            }
        )
    };
    let mut stated = binders.len();
    for constructor in constructors {
        let Some(result) = statement.constructor(constructor).result else {
            continue;
        };
        let entries: Vec<Node> = match statement.expression(result) {
            Expression::Operand { primary, postfixes }
                if matches!(statement.expression(primary), Expression::SelfType) =>
            {
                let mut postfixes = postfixes.into_iter();
                match (
                    postfixes.next().map(|first| statement.postfix(first)),
                    postfixes.next(),
                ) {
                    (Some(Postfix::Call(entries)), None) => entries.into_iter().collect(),
                    _ => Vec::new(),
                }
            }
            _ => Vec::new(),
        };
        // A positional entry goes to the next parameter that writes no
        // default, and a named one to the parameter of its name; a
        // parameter with a default that the result leaves out is found
        // there, and counts as repeated.
        let is_name = |entry: Node, parameter: Node| {
            matches!(
                statement.expression(statement.entry(entry).value),
                Expression::Name(written) if name(parameter) == Some(statement.token_text(written))
            )
        };
        let mut positional = entries
            .iter()
            .filter(|entry| statement.entry(**entry).name.is_none());
        let repeated = binders
            .iter()
            .take_while(|parameter| {
                let named = entries.iter().find(|entry| {
                    name(**parameter).is_some()
                        && statement
                            .entry(**entry)
                            .name
                            .map(|written| statement.token_text(written))
                            == name(**parameter)
                });
                match (named, has_default(**parameter)) {
                    (Some(entry), _) => is_name(*entry, **parameter),
                    (None, true) => true,
                    (None, false) => positional
                        .next()
                        .is_some_and(|entry| is_name(*entry, **parameter)),
                }
            })
            .count();
        stated = stated.min(repeated);
    }
    stated as u32
}

impl Frame {
    /// The frame of the block of `block`'s statements, among `statements`,
    /// whose names are read in `names`; `order` gives what termination
    /// states of each definition.
    pub fn of(
        statements: &[Statement<'_>],
        block: &[u32],
        order: &dyn Fn(u32) -> Stated,
        names: (&Names, &Program),
    ) -> Frame {
        let mut builder = TermBuilder::new();
        let mut bound = Map::new();
        let mut members: Vec<Laid> = Vec::new();
        // The member each name declared ahead is, until its definition.
        let mut ahead: Map<&str, Member> = Map::new();
        // The first definition of each name, by its statement.
        let mut definitions: Map<&str, u32> = Map::new();
        for &index in block {
            let statement = statements[index as usize];
            if let StatementForm::Definition { name, .. } = statement.statement(statement.root()) {
                definitions
                    .entry(statement.token_text(name))
                    .or_insert(index);
            }
        }
        // The names the statements laid so far give, and the statements
        // that give one again.
        let mut given: Set<&str> = Set::default();
        let mut again = Set::default();
        for &index in block {
            let statement = statements[index as usize];
            if let Some(binds) = crate::paths::bound(statement, index, names) {
                bound.insert(index, binds);
                continue;
            }
            let defines_ahead = matches!(statement.statement(statement.root()),
                StatementForm::Definition { name, .. } if ahead.contains_key(statement.token_text(name)));
            if let Some(name) = name_given(statement)
                && !given.insert(name)
                && !defines_ahead
            {
                again.insert(index);
            }
            let laid = |kind| Laid {
                statement: index,
                declared: None,
                kind,
            };
            match statement.statement(statement.root()) {
                StatementForm::Declaration { name, .. } => {
                    let written = statement.token_text(name);
                    let member = Member::of_index(members.len());
                    ahead.insert(written, member);
                    let definition = definitions
                        .get(written)
                        .copied()
                        .filter(|&definition| definition > index);
                    members.push(match definition {
                        Some(definition) => Laid {
                            statement: definition,
                            declared: Some(index),
                            kind: match type_defined(statements[definition as usize]) {
                                Some(defined) => Laying::Former {
                                    node: defined.node,
                                    parameters: defined.parameters,
                                },
                                None => Laying::Definition,
                            },
                        },
                        None => laid(Laying::Definition),
                    });
                }
                form => {
                    let declared = match form {
                        StatementForm::Definition { name, .. } => {
                            ahead.remove(statement.token_text(name))
                        }
                        _ => None,
                    };
                    match (type_defined(statement), declared) {
                        (Some(defined), former) => {
                            let former = former.unwrap_or_else(|| {
                                members.push(laid(Laying::Former {
                                    node: defined.node,
                                    parameters: defined.parameters,
                                }));
                                Member::of_index(members.len() - 1)
                            });
                            for (number, node) in defined.constructors.into_iter().enumerate() {
                                members.push(laid(Laying::Constructor {
                                    former,
                                    number: number as u32,
                                    node,
                                }));
                            }
                        }
                        (None, Some(_)) => {}
                        (None, None) => members.push(laid(match form {
                            StatementForm::External { .. } => Laying::External,
                            _ => Laying::Definition,
                        })),
                    }
                }
            }
        }
        for _ in &members {
            builder.reserve();
        }
        let placeholder = |builder: &mut TermBuilder| builder.sort(Some(Class::Free), None);
        for (index, laid) in members.iter().enumerate() {
            let member = Member::of_index(index);
            match laid.kind {
                Laying::Former { parameters, .. } => {
                    let type_ = placeholder(&mut builder);
                    builder.former(member, type_, parameters, None);
                }
                Laying::Constructor { former, .. } => {
                    let type_ = placeholder(&mut builder);
                    builder.constructor(member, former, type_);
                }
                Laying::External => {
                    let type_ = placeholder(&mut builder);
                    builder.external(member, type_);
                }
                Laying::Definition => {}
            }
        }
        let definitions: Vec<(Member, u32)> = members
            .iter()
            .enumerate()
            .filter(|(_, laid)| laid.kind == Laying::Definition)
            .map(|(index, laid)| (Member::of_index(index), laid.statement))
            .collect();
        let stated: Vec<Stated> = definitions
            .iter()
            .map(|&(_, statement)| order(statement))
            .collect();
        let holds: Vec<Box<[luminus_terms::Holds]>> = stated
            .iter()
            .map(|stated| stated.holds_in(&mut builder))
            .collect();
        let ending = |at: usize| (definitions[at].0, &stated[at].order[..], holds[at].clone());
        match definitions.len() {
            0 => {}
            1 => {
                let (member, _) = definitions[0];
                let (type_, body) = (placeholder(&mut builder), placeholder(&mut builder));
                builder.define(member, type_, body);
                builder.close_cycle(&[ending(0)]);
            }
            _ => {
                for &(member, _) in &definitions {
                    let type_ = placeholder(&mut builder);
                    builder.declare_ahead(member, type_);
                }
                for &(member, _) in &definitions {
                    let (type_, body) = (placeholder(&mut builder), placeholder(&mut builder));
                    builder.define(member, type_, body);
                }
                let cycle: Vec<_> = (0..definitions.len()).map(ending).collect();
                builder.close_cycle(&cycle);
            }
        }
        let block = builder.freeze().expect("a frame of placeholders");
        Frame {
            bound,
            again,
            ..Frame::new(block, members, statements)
        }
    }

    /// The frame of `block`, whose members are `members`, written by
    /// `statements`, the statements of the file: its maps of names made.
    pub fn new(block: Block, members: Vec<Laid>, statements: &[Statement<'_>]) -> Frame {
        let mut named = Map::new();
        let mut constructors: Map<Member, Map<Option<Box<str>>, Member>> = Map::new();
        for (index, laid) in members.iter().enumerate() {
            let member = Member::of_index(index);
            match laid.kind {
                Laying::Constructor { former, node, .. } => {
                    let statement = statements[laid.statement as usize];
                    let name = statement.constructor(node).name;
                    constructors
                        .entry(former)
                        .or_default()
                        .entry(name.map(|name| statement.token_text(name).into()))
                        .or_insert(member);
                }
                Laying::Definition | Laying::External | Laying::Former { .. } => {
                    for statement in std::iter::once(laid.statement).chain(laid.declared) {
                        named.entry(statement).or_insert(member);
                    }
                }
            }
        }
        Frame {
            bound: Map::new(),
            again: Set::default(),
            block,
            members,
            named,
            constructors,
            joins: Map::new(),
        }
    }

    /// The frame, `lists` giving the lists the join points of each of the
    /// statements `block` go down by, in the order of the source.
    pub fn with_joins(mut self, block: &[u32], lists: &dyn Fn(u32) -> Vec<Box<[u32]>>) -> Frame {
        for &statement in block {
            self.joins.insert(statement, lists(statement).into());
        }
        self
    }

    /// The list the join point that calls itself at `place` among those of
    /// the statement `statement`, in the order of the source, goes down
    /// by; none where the frame was given none.
    pub fn join_list(&self, statement: u32, place: usize) -> Option<&[u32]> {
        self.joins
            .get(&statement)
            .and_then(|lists| lists.get(place))
            .map(|list| &list[..])
    }

    /// Whether `statement` gives a name a statement of the block before
    /// it gives (LUS1007).
    pub fn gives_again(&self, statement: u32) -> bool {
        self.again.contains(&statement)
    }

    /// What a statement that makes no member binds, where it is one.
    pub fn bound(&self, statement: u32) -> Option<&Bound> {
        self.bound.get(&statement)
    }

    /// The member of the block a statement gives its name, where it gives
    /// one: its definition or its former, or what its forward declaration
    /// declares.
    pub fn named(&self, statement: u32) -> Option<Member> {
        self.named.get(&statement).copied()
    }

    /// The roles the members of the block play, each with its member: a
    /// `#[role(name)]` on the statement that defines it
    /// (`luminus_names::declared`). O(the members and their attributes).
    pub(crate) fn roles(&self, statements: &[Statement<'_>]) -> Vec<(luminus_names::Role, Member)> {
        let mut roles = Vec::new();
        for (index, laid) in self.members.iter().enumerate() {
            if matches!(laid.kind, Laying::Constructor { .. }) {
                continue;
            }
            let statement = &statements[laid.statement as usize];
            for (role, _) in luminus_names::declared(std::slice::from_ref(statement)) {
                roles.push((role, Member::of_index(index)));
            }
        }
        roles
    }

    /// The constructor of `former`, a `type` of the block, named `name`,
    /// or with no name where `name` is none.
    pub fn constructor(&self, former: Member, name: Option<&str>) -> Option<Member> {
        let constructors = self.constructors.get(&former)?;
        constructors.get(&name.map(Box::from)).copied()
    }

    /// The name of the one constructor of `former`, a `type` of the block,
    /// none inside where it has no name; none where it has not exactly one.
    pub fn only_constructor(&self, former: Member) -> Option<Option<&str>> {
        let constructors = self.constructors.get(&former)?;
        match constructors.len() {
            1 => constructors.keys().next().map(|name| name.as_deref()),
            _ => None,
        }
    }
}

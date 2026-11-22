//! The frame of the block in work (`scratchpad/kernel-on-machine/design.md`,
//! The block in work does not fit): what the checker reads of the block
//! besides the declarations of its members, which the try tells as facts.
//! All of it comes from the syntax, before the run:
//!
//! - **The members.** A statement that defines a `type` gives its former,
//!   then a constructor for each it writes, in the order of the text; any
//!   other definition gives one member.
//! - **The clock.** A block of one statement lays it alone: a former and
//!   its constructors each at a position of its own, a definition defined
//!   and its cycle closed. A block of several, a cycle of the file, lays
//!   its formers and constructors, then declares each definition ahead,
//!   defines each, and closes their one cycle.
//! - **Termination.** The list each definition of a cycle goes down by is
//!   given by whoever makes the frame: it is found from the calls the
//!   bodies make, which the syntax does not say.
//!
//! The terms the frame holds are placeholders that nothing reads: each
//! declaration is told by the try. The members of other blocks the terms
//! mention are imported by the store that grows, as they are written.
//!
//! - **The names.** The member a statement names, and each constructor of
//!   a `type` of the block by its name, are kept in maps made with the
//!   frame, so a rule finds either by one lookup.
//!
//! Time: O(the members of the block) to make; a lookup O(1) expected.

use luminus_structures::Map;
use luminus_syntax::{Expression, Node, Statement, StatementForm};
use luminus_terms::{Block, Class, Measure, Member, TermBuilder};

/// What the frame of a block holds.
pub struct Frame {
    /// The frame itself: the members, their clocks, the imports and the
    /// termination of each definition.
    pub block: Block,
    /// Each member, in the order of the block.
    pub members: Vec<Laid>,
    /// The member each statement names: its definition or its former.
    named: Map<u32, Member>,
    /// The constructors of each former of the block, by name.
    constructors: Map<Member, Map<Box<str>, Member>>,
}

/// A member of the block in work, as the syntax gives it.
#[derive(Clone, Copy, Debug)]
pub struct Laid {
    /// Its statement, by its index among the statements of the file.
    pub statement: u32,
    pub kind: Laying,
}

/// What a member is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Laying {
    /// A definition: its declared type and its value.
    Definition,
    /// A `type`, the node it is written by, with as many parameters.
    Former { node: Node, parameters: u32 },
    /// The constructor `number` of `former`, written by `node`.
    Constructor {
        former: Member,
        number: u32,
        node: Node,
    },
}

/// The `type` a statement defines, where it defines one: its node, its
/// parameters and its constructors.
fn type_of(statement: Statement<'_>) -> Option<(Node, u32, Vec<Node>)> {
    let StatementForm::Definition { value, .. } = statement.statement(statement.root()) else {
        return None;
    };
    let Expression::Type {
        parameters,
        constructors,
        ..
    } = statement.expression(value)
    else {
        return None;
    };
    let parameters = parameters.map_or(0, |parameters| parameters.count() as u32);
    Some((value, parameters, constructors.collect()))
}

impl Frame {
    /// The frame of the block of `block`'s statements, among `statements`,
    /// `order` gives the list each definition goes down by.
    pub fn of(
        statements: &[Statement<'_>],
        block: &[u32],
        order: &dyn Fn(u32) -> Vec<Measure>,
    ) -> Frame {
        let mut builder = TermBuilder::new();
        let mut members = Vec::new();
        for &index in block {
            let statement = statements[index as usize];
            let former = builder.reserve();
            match type_of(statement) {
                Some((node, parameters, constructors)) => {
                    members.push(Laid {
                        statement: index,
                        kind: Laying::Former { node, parameters },
                    });
                    for (number, node) in constructors.into_iter().enumerate() {
                        builder.reserve();
                        members.push(Laid {
                            statement: index,
                            kind: Laying::Constructor {
                                former,
                                number: number as u32,
                                node,
                            },
                        });
                    }
                }
                None => members.push(Laid {
                    statement: index,
                    kind: Laying::Definition,
                }),
            }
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
                Laying::Definition => {}
            }
        }
        let definitions: Vec<(Member, u32)> = members
            .iter()
            .enumerate()
            .filter(|(_, laid)| laid.kind == Laying::Definition)
            .map(|(index, laid)| (Member::of_index(index), laid.statement))
            .collect();
        let orders: Vec<Vec<Measure>> = definitions
            .iter()
            .map(|&(_, statement)| order(statement))
            .collect();
        let holds = Box::default();
        let ending = |at: usize| (definitions[at].0, &orders[at][..], Box::clone(&holds));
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
        Frame::new(block, members, statements)
    }

    /// The frame of `block`, whose members are `members`, written by
    /// `statements`, the statements of the file: its maps of names made.
    pub fn new(block: Block, members: Vec<Laid>, statements: &[Statement<'_>]) -> Frame {
        let mut named = Map::new();
        let mut constructors: Map<Member, Map<Box<str>, Member>> = Map::new();
        for (index, laid) in members.iter().enumerate() {
            let member = Member::of_index(index);
            match laid.kind {
                Laying::Constructor { former, node, .. } => {
                    let statement = statements[laid.statement as usize];
                    if let Some(name) = statement.constructor(node).name {
                        constructors
                            .entry(former)
                            .or_default()
                            .entry(statement.token_text(name).into())
                            .or_insert(member);
                    }
                }
                Laying::Definition | Laying::Former { .. } => {
                    named.entry(laid.statement).or_insert(member);
                }
            }
        }
        Frame {
            block,
            members,
            named,
            constructors,
        }
    }

    /// The member of the block a statement gives its name, where it gives
    /// one: its definition or its former.
    pub fn named(&self, statement: u32) -> Option<Member> {
        self.named.get(&statement).copied()
    }

    /// The constructor of `former`, a `type` of the block, named `name`.
    pub fn constructor(&self, former: Member, name: &str) -> Option<Member> {
        self.constructors.get(&former)?.get(name).copied()
    }
}

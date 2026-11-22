//! The frame of the block in work (`scratchpad/kernel-on-machine/design.md`,
//! The block in work does not fit): what the checker reads of the block
//! besides the declarations of its members, which the try tells as facts.
//! All of it comes from the syntax and the names, before the run:
//!
//! - **The members.** A statement that defines a `type` gives its former,
//!   then a constructor for each it writes, in the order of the text; any
//!   other definition gives one member.
//! - **The clock.** A block of one statement lays it alone: a former and
//!   its constructors each at a position of its own, a definition defined
//!   and its cycle closed. A block of several, a cycle of the file, lays
//!   its formers and constructors, then declares each definition ahead,
//!   defines each, and closes their one cycle.
//! - **The imports.** Each name a statement writes that the names of the
//!   file give a member of another block is imported, once.
//! - **Termination.** The list each definition of a cycle goes down by is
//!   given by whoever makes the frame: it is found from the calls the
//!   bodies make, which the syntax does not say.
//!
//! The terms the frame holds are placeholders that nothing reads: each
//! declaration is told by the try. A term kept beside them mentions each
//! import, so the frozen frame keeps them all in the order of `imported`.
//!
//! Time: O(the tokens of the block's statements), and a lookup of the
//! names for each name token.

use std::sync::Arc;

use luminus_elaborator::{Names, Stands};
use luminus_structures::Map;
use luminus_syntax::{Expression, Node, Statement, StatementForm, TokenKind};
use luminus_terms::{Block, Class, Measure, Member, Target, TermBuilder};

/// What the frame of a block holds.
pub struct Frame {
    /// The frame itself: the members, their clocks, the imports and the
    /// termination of each definition.
    pub block: Block,
    /// Each member, in the order of the block.
    pub members: Vec<Laid>,
    /// The target each imported member is mentioned by, by the address of
    /// its block and the member.
    pub imports: Map<(usize, Member), Target>,
    /// The members imported, in the order of the frame's imports.
    pub imported: Vec<(Arc<Block>, Member)>,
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
    /// under `names`; `order` gives the list each definition goes down by.
    pub fn of(
        statements: &[Statement<'_>],
        block: &[u32],
        names: &Names,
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
        let mut imports = Map::default();
        let mut imported_in_order = Vec::new();
        for &index in block {
            let statement = statements[index as usize];
            for token in statement.tokens(statement.root()) {
                if statement.token_kind(token) != TokenKind::Name {
                    continue;
                }
                if let Some(Stands::Member(imported, member)) =
                    names.stands(statement.token_text(token), index)
                {
                    let key = (Arc::as_ptr(imported) as usize, *member);
                    if !imports.contains_key(&key) {
                        let target = builder.import(imported, *member);
                        imports.insert(key, target);
                        imported_in_order.push((Arc::clone(imported), *member));
                    }
                }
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
        // A block keeps only the imports its terms reach, numbered by first
        // appearance: a term kept beside the members mentions each, in
        // the order the targets were given.
        let targets: Vec<_> = imported_in_order
            .iter()
            .map(|(block, member)| builder.import(block, *member))
            .collect();
        let mut kept = Vec::new();
        if let Some((&first, rest)) = targets.split_first() {
            let head = builder.mention(first, None);
            let arguments: Vec<_> = rest
                .iter()
                .map(|&target| builder.mention(target, None))
                .collect();
            kept.push(builder.application(head, &arguments));
        }
        let (block, _) = builder
            .freeze_keeping(&kept)
            .expect("a frame of placeholders");
        Frame {
            block,
            members,
            imports,
            imported: imported_in_order,
        }
    }

    /// The member of the block a statement gives its name, where it gives
    /// one: its definition or its former.
    pub fn named(&self, statement: u32) -> Option<Member> {
        self.members
            .iter()
            .position(|laid| {
                laid.statement == statement && !matches!(laid.kind, Laying::Constructor { .. })
            })
            .map(Member::of_index)
    }
}

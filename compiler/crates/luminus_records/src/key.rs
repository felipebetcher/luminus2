//! The key a record is kept under, made before the block is elaborated:
//! the content of the question, with no name of what it mentions in it.
//!
//! The key is the BLAKE3 hash of:
//!
//! - the formats of a record and of a block, the identity of the
//!   compiler its caller gives, and the limits the block is checked
//!   within, which only refuse, so a block that stood within one bound
//!   may not within another; and the tuning, but the switch of records
//!   itself. The tuning changes no answer, and it may change the block
//!   proposed, as a certificate may differ where an answer may not: a
//!   record is the elaboration under the tuning that made it, so a
//!   check under another tuning elaborates, which is what the tests of
//!   a tuning check (`luminus_cli/tests/runner`, `tunings`). The run
//!   with records off finds the records of the run with them on, and
//!   holds each against an elaboration;
//! - what the file is that the elaboration reads of its header: whether
//!   it is of the library and whether it is the root module of a build;
//! - the skeleton of the statements of the block: each token's kind and
//!   text, with no place and no comment, but each name that mentions a
//!   member of another block (`luminus_elaborator::mentions`, the walk
//!   that groups the blocks), written as its number in the order of
//!   mention; a name the block defines is its own text;
//! - for each member mentioned, in that order, its interface: its kind,
//!   its type and for a `type` each constructor with its name, whether
//!   it is `public` and its type, the names of parameters and fields
//!   among them, and neither its own name nor its body.
//!
//! So a rename of a definition, or its move to another module, leaves
//! the keys of its users as they were, and so does a change of its body;
//! a change of the name of a parameter does not. The texts of the
//! mentions are no part of the key: a record keeps their hash, and
//! verifying it asks that the source writes the same (`Keyed::texts`),
//! so two sources under one key never take each other's record. Which
//! names are mentions, and what each resolves to, is read off the
//! syntax and the scope before elaboration, by the order resolution
//! reads them (`luminus_elaborator`, `resolve.rs`): the names of the file
//! before the statement, a path from a root, then the modules bare in
//! the file. Where it reads otherwise than the elaboration, the key is a
//! worse index and never a wrong one: the reads decide.
//!
//! Time: O(the tokens of the block), a lookup for each step of each
//! mention, and the hash of the type of each member mentioned and of its
//! constructors, made once in a run (`Hashes`).

use std::sync::Arc;

use luminus_cache::Key;
use luminus_elaborator::{BlockSource, Found, Reached, Stands, answers, mentions, written};
use luminus_kernel::{Collection, Limits, Part, Shortcuts, Stacks, Tuning};
use luminus_structures::{Map, Set};
use luminus_syntax::Statement;
use luminus_terms::{Block, Declaration, Member, Read as _};

use crate::hashes::Hashes;
use crate::naming::{Naming, Scope};
use crate::words::Out;

/// The key of a block, and the hash of the texts of its mentions, which
/// its record keeps and its verification compares; and where the block's
/// statements stand in its file. A record writes a statement as its
/// place among the statements of its block, and is read back through the
/// block where it stands now: a block moved in its file, or to another,
/// keeps its key.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Keyed {
    pub key: Key,
    pub texts: [u8; 16],
    pub(crate) statements: Vec<u32>,
}

impl Keyed {
    /// The first statement of the block in its file.
    #[must_use]
    pub fn first_statement(&self) -> u32 {
        self.statements.first().copied().unwrap_or(0)
    }

    /// The place among the statements of the block of a statement of
    /// its file.
    pub(crate) fn place_of(&self, statement: u32) -> Option<u32> {
        self.statements
            .iter()
            .position(|&own| own == statement)
            .map(|place| place as u32)
    }
}

/// The statement of the file at a place among the statements of the
/// block.
pub(crate) fn statement_at(statements: &[u32], place: u32) -> Option<u32> {
    statements.get(place as usize).copied()
}

/// The key of a block before it is elaborated, in the scope it will be
/// elaborated in. `compiler` is an identity of the compiler that changes
/// with any rule.
#[must_use]
pub fn key(
    statements: &[Statement<'_>],
    block: &BlockSource,
    scope: Scope<'_>,
    limits: Limits,
    compiler: &[u8],
    naming: &mut Naming,
    hashes: &mut Hashes,
) -> Keyed {
    let mut key = Out::default();
    key.text("the key of a block");
    key.word(crate::FORMAT);
    key.word(luminus_terms::FORMAT);
    key.bytes(compiler);
    let Limits {
        steps,
        stack,
        space,
        unfoldings,
        operations,
        merges,
        splits,
        tuning,
    } = limits;
    for budget in [
        steps,
        stack as u64,
        space as u64,
        u64::from(unfoldings),
        operations,
        merges,
        u64::from(splits),
    ] {
        key.0.extend_from_slice(&budget.to_le_bytes());
    }
    tuned(&mut key, tuning);
    let header = scope.names.header();
    key.flag(header.library);
    key.flag(header.root_module);
    // The names the block defines are its own text.
    let own: Set<&str> = block
        .statements
        .iter()
        .flat_map(|&index| {
            let statement = statements[index as usize];
            written(statement)
                .into_iter()
                .map(move |token| statement.token_text(token))
        })
        .collect();
    let mut texts = Out::default();
    // Each mention by what it writes, the head and the fields after it,
    // with its number and the statement it is first written in.
    let mut numbered: Map<String, (u32, u32, Vec<String>)> = Map::default();
    for &index in &block.statements {
        let statement = statements[index as usize];
        let mut mentioned: Map<u32, String> = Map::default();
        for (token, fields) in mentions(statement) {
            let head = statement.token_text(token);
            if own.contains(head) {
                continue;
            }
            let path: Vec<String> = std::iter::once(head.to_owned())
                .chain(
                    fields
                        .iter()
                        .map(|field| statement.token_text(*field).to_owned()),
                )
                .collect();
            let written = path.join(".");
            let count = numbered.len() as u32;
            let number = numbered
                .entry(written.clone())
                .or_insert((count, index, path))
                .0;
            mentioned.insert(token.word(), format!("mention {number}"));
            texts.text(&written);
        }
        key.word(statement.token_count(statement.root()) as u32);
        for token in statement.tokens(statement.root()) {
            key.text(&format!("{:?}", statement.token_kind(token)));
            match mentioned.get(&token.word()) {
                Some(mention) => key.text(mention),
                None => key.text(statement.token_text(token)),
            }
        }
    }
    for (_, (_, before, path)) in &numbered {
        match resolve(scope, path, *before) {
            Some((block, member)) => match interface(&block, member, scope, naming, hashes) {
                Some(interface) => {
                    key.word(1);
                    key.0.extend_from_slice(&interface);
                }
                None => key.word(2),
            },
            None => key.word(0),
        }
    }
    let texts = *blake3::hash(&texts.0).as_bytes();
    let mut kept = [0; 16];
    kept.copy_from_slice(&texts[..16]);
    Keyed {
        key: Key::of(&key.0),
        texts: kept,
        statements: block.statements.clone(),
    }
}

/// Writes the tuning into a key, but the switch of records. `Tuning` is
/// destructured with no rest, so a knob added does not compile here
/// until it is in the key.
fn tuned(key: &mut Out, tuning: Tuning) {
    let Tuning {
        collection: Collection { during, after },
        shortcuts:
            Shortcuts {
                kept,
                mentions,
                values,
                pairs,
                types,
                neutral_types,
                through,
                walked,
                computing,
                single,
                stuck,
                records: _,
            },
        stacks: Stacks { room, first },
        woken,
        replayed,
        nested,
    } = tuning;
    for count in [during, after, room, first] {
        key.0.extend_from_slice(&(count as u64).to_le_bytes());
    }
    for flag in [
        kept,
        mentions,
        values,
        pairs,
        types,
        neutral_types,
        through,
        walked,
        computing,
        single,
        stuck,
    ] {
        key.flag(flag);
    }
    key.text(&format!("{woken:?} {replayed:?} {nested:?}"));
}

/// The member a path a statement writes resolves to, read in the order
/// resolution reads a name of no local and of no member of the block.
fn resolve(scope: Scope<'_>, path: &[String], before: u32) -> Option<(Arc<Block>, Member)> {
    let (names, program) = (scope.names, scope.program);
    let (head, fields) = path.split_first()?;
    let through = |mut stands: &Stands, fields: &[String]| -> Option<(Arc<Block>, Member)> {
        for field in fields {
            match stands {
                Stands::Module(module) => match module.field(field) {
                    (Found::Public, Some(next)) => stands = next,
                    _ => return None,
                },
                _ => break,
            }
        }
        match stands {
            Stands::Member(block, member) => Some((Arc::clone(block), *member)),
            _ => None,
        }
    };
    if let Some(stands) = answers::name(names, head, before) {
        return through(stands, fields);
    }
    if !fields.is_empty() && answers::root(program, head) {
        let mut reached = head.clone();
        for (taken, field) in fields.iter().enumerate() {
            reached.push('.');
            reached.push_str(field);
            match answers::path(program, &reached)? {
                Reached::Folder => {}
                Reached::File(file) => return through(program.module(file)?, &fields[taken + 1..]),
            }
        }
        return None;
    }
    for module in &names.header().bare {
        if let (Found::Public, Some(stands)) = module.field(head) {
            return through(stands, fields);
        }
    }
    None
}

/// The interface of a member: its kind, its type, and for a `type` each
/// constructor with its name, whether it is `public` and its type; not
/// its own name, nor its body, nor what its block states of it beside.
fn interface(
    block: &Arc<Block>,
    member: Member,
    scope: Scope<'_>,
    naming: &mut Naming,
    hashes: &mut Hashes,
) -> Option<[u8; 32]> {
    let mut out = Out::default();
    out.text("an interface");
    let declaration = block.declaration(member)?;
    let kind = match declaration {
        Declaration::Declared { .. } | Declaration::Definition { .. } => "a definition".to_owned(),
        Declaration::External {
            mark,
            variadic,
            polarities,
            depth,
            ..
        } => format!("an external {mark:?} {variadic:?} {polarities:?} {depth:?}"),
        Declaration::Former {
            parameters, tag, ..
        } => format!("a type {parameters} {tag:?}"),
        Declaration::Constructor { former, number, .. } => {
            format!("a constructor {} {number}", former.index())
        }
    };
    out.text(&kind);
    out.0
        .extend_from_slice(&hashes.part(block, member, Part::Type, naming, scope)?);
    if let Declaration::Former { .. } = declaration
        && let Some(constructors) = answers::constructors(scope.names, scope.program, block, member)
    {
        out.count(constructors.len());
        for constructor in constructors {
            out.text(constructor.name.as_deref().unwrap_or(""));
            out.flag(constructor.public);
            out.0.extend_from_slice(&hashes.part(
                block,
                constructor.member,
                Part::Type,
                naming,
                scope,
            )?);
        }
    }
    Some(*blake3::hash(&out.0).as_bytes())
}

//! The record of a block a run keeps for the next: the block with what
//! it read, taken again where the reads answer the same
//! (`compiler/architecture.md`, What a run keeps).
//!
//! A record is kept under the key of its block (`key.rs`), made before
//! the block is elaborated. It is, in this order: its format; the hash of
//! the texts of the mentions of its source; the table of the members of
//! other blocks it names, each block by the name another run finds it
//! by (`naming.rs`); its reads, each a question and the hash of its
//! answer (`reads.rs`); and what the block gives (`record.rs`), each part
//! framed on its own, so two records are compared a part at a time
//! (`parting`). So
//! verification reads the head of the bytes and stops before the block.
//! The hash of an answer is kept to its first `ANSWER` bytes, 128 bits,
//! the width of rustc's fingerprints: the reads are most of a record.
//!
//! - `c_types`: the C type of an external that crosses to C, as words.
//! - `hashes`: the hash of each part of a member a rule reads.
//! - `key`: the key a record is kept under, the content of the question.
//! - `naming`: how a record names a block of another run, and how a run
//!   finds it again.
//! - `reads`: each way the block depended on what is outside it, and
//!   the one answer to each.
//! - `record`: what a record holds of the block and of what it gives,
//!   written as bytes and taken back.
//! - `words`: the encoding of what a record holds beside the blocks.
//!
//! Time: verifying a record is O(its reads), each a lookup or the hash of
//! a part of a member, never its block; taking one is O(its bytes) and
//! the kernel's check of its block; two records are compared in O(their
//! bytes). Space: the bytes of the record.

mod c_types;
mod hashes;
mod key;
mod naming;
mod reads;
mod record;
mod words;

use std::sync::Arc;

use luminus_elaborator::Elaborated;
use luminus_kernel::Kernel;
use luminus_terms::{Block, Digest, Member};

pub use hashes::Hashes;
pub use key::{Keyed, key};
pub use naming::{BlockName, Naming, Scope};
pub use record::{FORMAT, Miss, Refused};
pub use words::Unreadable;

use reads::{Answering, Question};
use record::Outside;
use words::{In, Out};

/// The bytes of the hash of an answer a record keeps.
const ANSWER: usize = 16;

/// What a record keeps of the hash of an answer.
type Answer = [u8; ANSWER];

fn kept(digest: &Digest) -> Answer {
    let mut answer = [0; ANSWER];
    answer.copy_from_slice(&digest[..ANSWER]);
    answer
}

/// The record of a block as bytes, in a scope that names each block it
/// names: what the block gives, and each read with the hash of what it
/// gave.
///
/// # Errors
///
/// Where the block has no record (`Refused`).
pub fn write(
    elaborated: &Elaborated,
    keyed: &Keyed,
    naming: &mut Naming,
    scope: Scope<'_>,
    hashes: &mut Hashes,
) -> Result<Vec<u8>, Refused> {
    let mut outside = Outside::default();
    let gives = record::write(elaborated, keyed, naming, scope, &mut outside)?;
    let questions = reads::questions(elaborated, keyed, naming, scope, &mut outside)?;
    let held = outside.held.clone();
    let numbered = outside.members.clone();
    let members = |number: u32| -> Option<(Arc<Block>, Member)> {
        let &(block, member) = numbered.get(number as usize)?;
        let block = held.get(block as usize)?;
        Some((Arc::clone(block), block.member(member)?))
    };
    let blocks = |number: u32| held.get(number as usize).cloned();
    let mut answering = Answering {
        naming,
        scope,
        hashes,
        statements: &keyed.statements,
    };
    let mut answered = Vec::with_capacity(questions.len());
    for question in &questions {
        let digest = answering
            .answer(question, &members, &blocks)
            .ok_or(Refused::Unnamed)?;
        answered.push(digest);
    }
    let mut out = Out::default();
    out.word(FORMAT);
    out.word(luminus_terms::FORMAT);
    out.0.extend_from_slice(&keyed.texts);
    out.count(outside.blocks.len());
    for name in &outside.blocks {
        name.write(&mut out);
    }
    out.count(outside.members.len());
    for &(block, member) in &outside.members {
        out.word(block);
        out.word(member);
    }
    out.count(questions.len());
    for (question, digest) in questions.iter().zip(&answered) {
        question.write(&mut out);
        out.0.extend_from_slice(&kept(digest));
    }
    out.0.extend_from_slice(&gives);
    Ok(out.0)
}

/// The head of a record: the blocks it names, its members, and its
/// reads.
struct Head {
    texts: [u8; 16],
    blocks: Vec<BlockName>,
    members: Vec<(u32, u32)>,
    reads: Vec<(Question, Answer)>,
}

fn head(from: &mut In<'_>) -> Result<Head, Unreadable> {
    if from.word()? != FORMAT || from.word()? != luminus_terms::FORMAT {
        return Err(Unreadable);
    }
    let texts = from.answer()?;
    let count = from.count()?;
    let blocks = (0..count)
        .map(|_| BlockName::read(from))
        .collect::<Result<Vec<_>, _>>()?;
    let count = from.count()?;
    let members = (0..count)
        .map(|_| Ok((from.word()?, from.word()?)))
        .collect::<Result<Vec<_>, Unreadable>>()?;
    let count = from.count()?;
    let reads = (0..count)
        .map(|_| Ok((Question::read(from)?, from.answer()?)))
        .collect::<Result<Vec<_>, Unreadable>>()?;
    Ok(Head {
        texts,
        blocks,
        members,
        reads,
    })
}

/// Why a record does not hold.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Unheld {
    /// The source names other members than it did: its key is the same
    /// and the texts of its mentions are not.
    Rewritten,
    /// The read of this number, in the order made, is the first that
    /// gives otherwise, or names what the run no longer holds; with its
    /// kind.
    Changed {
        read: usize,
        kind: &'static str,
    },
    Unreadable,
}

/// A record whose every read gives what it gave, in the scope it was
/// verified in. Only `verify` makes one, and only `take` reads its
/// block: a record is never taken unverified, nor in another scope.
pub struct Holding<'b, 's> {
    bytes: &'b [u8],
    scope: Scope<'s>,
    /// Where the statements of the block stand in its file.
    statements: Vec<u32>,
    head: Head,
    /// Where what the block gives begins, after the head.
    gives: usize,
}

/// Whether every read of a record gives now what it gave, read in the
/// order made and stopped at the first that does not. It reads the head
/// of the record and never its block: each read is a lookup, and a part
/// the hash of its terms, made once for the `Hashes` it is given.
///
/// # Errors
///
/// The first read that gives otherwise, or why the bytes are no record
/// of this key (`Unheld`).
pub fn verify<'b, 's>(
    bytes: &'b [u8],
    keyed: &Keyed,
    naming: &mut Naming,
    scope: Scope<'s>,
    hashes: &mut Hashes,
) -> Result<Holding<'b, 's>, Unheld> {
    let mut from = In::new(bytes);
    let head = head(&mut from).map_err(|_| Unheld::Unreadable)?;
    if head.texts != keyed.texts {
        return Err(Unheld::Rewritten);
    }
    let resolved: Vec<Option<Arc<Block>>> = head
        .blocks
        .iter()
        .map(|name| naming.find(name, scope))
        .collect();
    let members = |number: u32| -> Option<(Arc<Block>, Member)> {
        let &(of, member) = head.members.get(number as usize)?;
        let of = resolved.get(of as usize)?.as_ref()?;
        Some((Arc::clone(of), of.member(member)?))
    };
    let blocks = |number: u32| resolved.get(number as usize)?.clone();
    let mut answering = Answering {
        naming,
        scope,
        hashes,
        statements: &keyed.statements,
    };
    for (number, (question, digest)) in head.reads.iter().enumerate() {
        if answering
            .answer(question, &members, &blocks)
            .map(|now| kept(&now))
            != Some(*digest)
        {
            return Err(Unheld::Changed {
                read: number,
                kind: question.kind(),
            });
        }
    }
    Ok(Holding {
        bytes,
        scope,
        statements: keyed.statements.clone(),
        gives: from.at(),
        head,
    })
}

impl Holding<'_, '_> {
    /// How many reads were asked again to verify it.
    #[must_use]
    pub fn reads(&self) -> usize {
        self.head.reads.len()
    }
}

/// What a record that holds gives, each block it names found in the
/// scope it was verified in, and its block shown to the kernel:
/// `Elaborated` as elaborating the block would give it, which is given
/// only once the kernel admits the block.
///
/// # Errors
///
/// Where the bytes after the head are no record of this format, a block
/// it names is not in the run, or the kernel refuses the block (`Miss`).
pub fn take(
    holding: Holding<'_, '_>,
    naming: &mut Naming,
    kernel: &mut Kernel,
) -> Result<Elaborated, Miss> {
    let mut framed = In::from(holding.bytes, holding.gives);
    let joined: Vec<u8> = record::parts(&mut framed)?.concat();
    if !framed.ended() {
        return Err(Miss::Unreadable);
    }
    let mut from = In::new(&joined);
    let taken = record::take(
        &mut from,
        &holding.statements,
        &holding.head.blocks,
        &holding.head.members,
        naming,
        holding.scope,
        kernel,
    )?;
    if !from.ended() {
        return Err(Miss::Unreadable);
    }
    Ok(taken)
}

/// Where two records of one key part: the first read the two ask
/// otherwise, or what the blocks give. A record that holds and the
/// record of the block elaborated again in the same scope are the same
/// bytes; where they are not, the elaboration read something no read of
/// the record asks, between the read before where they part and that
/// one.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Parting {
    /// One record cannot be read.
    Unreadable,
    /// The texts of the mentions differ.
    Texts,
    /// The read of this number, the record's and the elaboration's, or
    /// none where one asked no more.
    Read {
        number: usize,
        recorded: Option<String>,
        made: Option<String>,
    },
    /// The reads are the same, and this part of what the blocks give is
    /// not (`record::PARTS`).
    Gives(&'static str),
}

impl std::fmt::Display for Parting {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Unreadable => write!(formatter, "a record cannot be read"),
            Self::Texts => write!(formatter, "the texts of the mentions differ"),
            Self::Read {
                number,
                recorded,
                made,
            } => {
                let or_none = |read: &Option<String>| read.clone().unwrap_or("no more".to_owned());
                write!(
                    formatter,
                    "read {number} is {} in the record and {} in the elaboration",
                    or_none(recorded),
                    or_none(made)
                )
            }
            Self::Gives(part) => write!(
                formatter,
                "the reads agree and {part} of what the blocks give differ"
            ),
        }
    }
}

/// Where the record kept and the record of the elaboration part, or
/// nothing where they are the same bytes. O(the bytes of the two).
#[must_use]
pub fn parting(recorded: &[u8], made: &[u8]) -> Option<Parting> {
    if recorded == made {
        return None;
    }
    let (mut first, mut second) = (In::new(recorded), In::new(made));
    let (Ok(one), Ok(other)) = (head(&mut first), head(&mut second)) else {
        return Some(Parting::Unreadable);
    };
    if one.texts != other.texts {
        return Some(Parting::Texts);
    }
    let describe = |head: &Head, number: usize| -> Option<String> {
        let (question, _) = head.reads.get(number)?;
        Some(question.describe(&head.blocks, &head.members))
    };
    let count = one.reads.len().max(other.reads.len());
    for number in 0..count {
        let same = match (one.reads.get(number), other.reads.get(number)) {
            (Some((question, _)), Some((again, _))) => {
                question.describe(&one.blocks, &one.members)
                    == again.describe(&other.blocks, &other.members)
            }
            _ => false,
        };
        if !same {
            return Some(Parting::Read {
                number,
                recorded: describe(&one, number),
                made: describe(&other, number),
            });
        }
    }
    let (Ok(given), Ok(again)) = (record::parts(&mut first), record::parts(&mut second)) else {
        return Some(Parting::Unreadable);
    };
    let part = given
        .iter()
        .zip(&again)
        .position(|(one, other)| one != other)
        .map_or("the end", |part| record::PARTS[part]);
    Some(Parting::Gives(part))
}

/// The kind of each read of a record, in the order made, for counting.
///
/// # Errors
///
/// Where the bytes are no record of this format.
pub fn read_kinds(bytes: &[u8]) -> Result<Vec<&'static str>, Unreadable> {
    let head = head(&mut In::new(bytes))?;
    Ok(head
        .reads
        .iter()
        .map(|(question, _)| question.kind())
        .collect())
}

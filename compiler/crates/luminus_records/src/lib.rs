//! The record of a block a run keeps for the next: the block with what
//! it read, taken again where the reads answer the same
//! (`compiler/architecture.md`, What a run keeps).
//!
//! A record is kept under the key of its block (`key.rs`), made before
//! the block is elaborated. It is, in this order: its format; the hash of
//! the texts of the mentions of its source; the table of the members of
//! other blocks it names, each block by the name another run finds it
//! by (`naming.rs`); its reads, each a question and the hash of its
//! answer (`reads.rs`); and what the block gives (`record.rs`). So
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
    let gives = record::write(elaborated, naming, scope, &mut outside)?;
    let questions = reads::questions(elaborated, naming, scope, &mut outside)?;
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

/// What verifying a record found.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Verified {
    /// Every read gives what it gave.
    Holds,
    /// The source names other members than it did: its key is the same
    /// and the texts of its mentions are not.
    Rewritten,
    /// The read of this number, in the order made, is the first that
    /// gives otherwise, or names what the run no longer holds.
    Changed(usize),
    Unreadable,
}

/// Whether every read of a record gives now what it gave, read in the
/// order made and stopped at the first that does not. It reads the head
/// of the record and never its block: each read is a lookup, and a part
/// the hash of its terms, made once in a run (`Hashes`).
pub fn verify(
    bytes: &[u8],
    keyed: &Keyed,
    naming: &mut Naming,
    scope: Scope<'_>,
    hashes: &mut Hashes,
) -> Verified {
    let Ok(head) = head(&mut In::new(bytes)) else {
        return Verified::Unreadable;
    };
    if head.texts != keyed.texts {
        return Verified::Rewritten;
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
    };
    for (number, (question, digest)) in head.reads.iter().enumerate() {
        if answering
            .answer(question, &members, &blocks)
            .map(|now| kept(&now))
            != Some(*digest)
        {
            return Verified::Changed(number);
        }
    }
    Verified::Holds
}

/// What a record gives, each block it names found in the scope, and its
/// block shown to the kernel: `Elaborated` as elaborating the block
/// would give it.
///
/// # Errors
///
/// Where the bytes are no record of this format, a block it names is not
/// in the run, or the kernel refuses the block (`Miss`).
pub fn take(
    bytes: &[u8],
    naming: &mut Naming,
    scope: Scope<'_>,
    kernel: &mut Kernel,
) -> Result<Elaborated, Miss> {
    let mut from = In::new(bytes);
    let head = head(&mut from)?;
    let taken = record::take(
        &mut from,
        &head.blocks,
        &head.members,
        naming,
        scope,
        kernel,
    )?;
    if !from.ended() {
        return Err(Miss::Unreadable);
    }
    Ok(taken)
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

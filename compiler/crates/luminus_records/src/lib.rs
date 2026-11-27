//! The record of a block a run keeps for the next: the block with what
//! it read, taken again where the reads answer the same
//! (`compiler/architecture.md`, What a run keeps).
//!
//! - `c_types`: the C type of an external that crosses to C, as words.
//! - `hashes`: the hash of each part of a member a rule reads.
//! - `naming`: how a record names a block of another run, and how a run
//!   finds it again.
//! - `record`: what a record holds of the block and of what it gives,
//!   written as bytes and taken back.
//! - `words`: the encoding of what a record holds beside the blocks.

mod c_types;
mod hashes;
mod naming;
mod record;
mod words;

use luminus_elaborator::Elaborated;
use luminus_kernel::Kernel;

pub use hashes::Hashes;
pub use naming::{BlockName, Naming, Scope};
pub use record::{FORMAT, Miss, Refused};
pub use words::Unreadable;

use record::Outside;
use words::{In, Out};

/// The record of a block as bytes: what the block gives, in a scope that
/// names each block it names (`naming.rs`).
///
/// # Errors
///
/// Where the block has no record (`Refused`).
pub fn write(
    elaborated: &Elaborated,
    naming: &mut Naming,
    scope: Scope<'_>,
) -> Result<Vec<u8>, Refused> {
    let mut outside = Outside::default();
    let gives = record::write(elaborated, naming, scope, &mut outside)?;
    let mut out = Out::default();
    out.word(FORMAT);
    out.word(luminus_terms::FORMAT);
    out.count(outside.blocks.len());
    for name in &outside.blocks {
        name.write(&mut out);
    }
    out.count(outside.members.len());
    for &(block, member) in &outside.members {
        out.word(block);
        out.word(member);
    }
    out.0.extend_from_slice(&gives);
    Ok(out.0)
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
    if from.word()? != FORMAT || from.word()? != luminus_terms::FORMAT {
        return Err(Miss::Unreadable);
    }
    let count = from.count()?;
    let blocks = (0..count)
        .map(|_| BlockName::read(&mut from))
        .collect::<Result<Vec<_>, _>>()?;
    let count = from.count()?;
    let members = (0..count)
        .map(|_| Ok((from.word()?, from.word()?)))
        .collect::<Result<Vec<_>, Unreadable>>()?;
    let taken = record::take(&mut from, &blocks, &members, naming, scope, kernel)?;
    if !from.ended() {
        return Err(Miss::Unreadable);
    }
    Ok(taken)
}

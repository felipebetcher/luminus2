//! The C type of an external that crosses to C, as words and back: the
//! one part of what a block gives that is no term and nests.
//!
//! A type is written in preorder, each node its tag, its data and how
//! many children follow it; it is read back from the end, each node
//! taking its children from a stack, so neither way nests on the stack
//! of the thread. O(the nodes) each way.

use luminus_kernel::{CType, Prototype};

use crate::words::{In, Out, Unreadable};

pub(crate) fn write_prototype(out: &mut Out, prototype: &Prototype) {
    out.count(prototype.parameters.len());
    for parameter in &prototype.parameters {
        write(out, parameter);
    }
    match prototype.variadic {
        None => out.word(0),
        Some(before) => out.count(before + 1),
    }
    match &prototype.result {
        None => out.word(0),
        Some(result) => {
            out.word(1);
            write(out, result);
        }
    }
}

pub(crate) fn read_prototype(from: &mut In<'_>) -> Result<Prototype, Unreadable> {
    let count = from.count()?;
    let parameters = (0..count)
        .map(|_| read(from))
        .collect::<Result<Vec<_>, _>>()?;
    let variadic = (from.word()? as usize).checked_sub(1);
    let result = match from.word()? {
        0 => None,
        1 => Some(read(from)?),
        _ => return Err(Unreadable),
    };
    Ok(Prototype {
        parameters,
        variadic,
        result,
    })
}

/// A number of 64 bits, as two words, the low one first.
fn wide(out: &mut Out, value: u64) {
    out.0.extend_from_slice(&value.to_le_bytes());
}

fn read_wide(from: &mut In<'_>) -> Result<u64, Unreadable> {
    let [low, high] = [from.word()?, from.word()?].map(u32::to_le_bytes);
    let mut bytes = [0; 8];
    bytes[..4].copy_from_slice(&low);
    bytes[4..].copy_from_slice(&high);
    Ok(u64::from_le_bytes(bytes))
}

fn write(out: &mut Out, root: &CType) {
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        let children: &[CType] = match node {
            CType::Number { bytes, signed } => {
                out.word(0);
                out.word(u32::from(*bytes));
                out.flag(*signed);
                &[]
            }
            CType::Byte => {
                out.word(1);
                &[]
            }
            CType::Float { bytes } => {
                out.word(2);
                out.word(u32::from(*bytes));
                &[]
            }
            CType::Address => {
                out.word(3);
                &[]
            }
            CType::Vector {
                lane_bytes,
                count,
                signed,
            } => {
                out.word(8);
                out.word(u32::from(*lane_bytes));
                wide(out, *count);
                out.flag(*signed);
                &[]
            }
            CType::Array(element, count) => {
                out.word(4);
                wide(out, *count);
                std::slice::from_ref(&**element)
            }
            CType::Unaligned(field) => {
                out.word(5);
                std::slice::from_ref(&**field)
            }
            CType::Record(fields) => {
                out.word(6);
                out.count(fields.len());
                fields
            }
            CType::Variant {
                records,
                size,
                align,
                tag,
            } => {
                out.word(7);
                out.count(records.len());
                wide(out, *size);
                wide(out, *align);
                out.word(u32::from(*tag));
                records
            }
        };
        stack.extend(children.iter().rev());
    }
}

/// A node read, before its children are taken.
enum Read {
    Leaf(CType),
    Array(u64),
    Unaligned,
    Record(usize),
    Variant {
        count: usize,
        size: u64,
        align: u64,
        tag: u8,
    },
}

fn read(from: &mut In<'_>) -> Result<CType, Unreadable> {
    // The nodes in preorder: one root, so the children owed count down.
    let mut nodes = Vec::new();
    let mut owed = 1usize;
    while owed > 0 {
        owed -= 1;
        let node = match from.word()? {
            0 => Read::Leaf(CType::Number {
                bytes: u8::try_from(from.word()?).map_err(|_| Unreadable)?,
                signed: from.flag()?,
            }),
            1 => Read::Leaf(CType::Byte),
            2 => Read::Leaf(CType::Float {
                bytes: u8::try_from(from.word()?).map_err(|_| Unreadable)?,
            }),
            3 => Read::Leaf(CType::Address),
            8 => Read::Leaf(CType::Vector {
                lane_bytes: u8::try_from(from.word()?).map_err(|_| Unreadable)?,
                count: read_wide(from)?,
                signed: from.flag()?,
            }),
            4 => {
                owed += 1;
                Read::Array(read_wide(from)?)
            }
            5 => {
                owed += 1;
                Read::Unaligned
            }
            6 => {
                let count = from.count()?;
                owed += count;
                Read::Record(count)
            }
            7 => {
                let count = from.count()?;
                owed += count;
                Read::Variant {
                    count,
                    size: read_wide(from)?,
                    align: read_wide(from)?,
                    tag: u8::try_from(from.word()?).map_err(|_| Unreadable)?,
                }
            }
            _ => return Err(Unreadable),
        };
        nodes.push(node);
    }
    // From the end, each node takes its children, the first on top.
    let mut built: Vec<CType> = Vec::new();
    let take = |count: usize, built: &mut Vec<CType>| -> Result<Vec<CType>, Unreadable> {
        if count > built.len() {
            return Err(Unreadable);
        }
        Ok(built.drain(built.len() - count..).rev().collect())
    };
    for node in nodes.into_iter().rev() {
        let value = match node {
            Read::Leaf(value) => value,
            Read::Array(count) => {
                let element = take(1, &mut built)?.pop().ok_or(Unreadable)?;
                CType::Array(Box::new(element), count)
            }
            Read::Unaligned => {
                let field = take(1, &mut built)?.pop().ok_or(Unreadable)?;
                CType::Unaligned(Box::new(field))
            }
            Read::Record(count) => CType::Record(take(count, &mut built)?),
            Read::Variant {
                count,
                size,
                align,
                tag,
            } => CType::Variant {
                records: take(count, &mut built)?,
                size,
                align,
                tag,
            },
        };
        built.push(value);
    }
    match (built.pop(), built.is_empty()) {
        (Some(value), true) => Ok(value),
        _ => Err(Unreadable),
    }
}

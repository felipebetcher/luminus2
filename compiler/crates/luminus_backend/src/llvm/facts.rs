//! The facts of the proofs as LLVM names them (`code_form.md`, 3, The
//! facts): the one place a fact of the form becomes LLVM text, and the
//! one switch, `--no-attributes`, under which none is written.
//!
//! A fact only lets LLVM assume what the proofs say holds. Without the
//! facts a program computes the same answers, slower: so a program whose
//! answers differ with and without them holds a wrong fact, and the
//! runner runs each program both ways.
//!
//! Time: O(1) for each fact. Space: its text.

use super::text::{literal, type_text};
use crate::code::declarations::{FunctionFacts, ScalarFacts};
use crate::code::function::NoWrap;
use crate::code::types::MachineType;
use std::fmt::Write as _;

/// Whether the emitter writes the facts of the proofs.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Facts {
    Written,
    /// None, as `--no-attributes` asks.
    Unwritten,
}

/// A fact of the form, where the emitter may write it.
pub(super) enum Fact {
    /// What an arithmetic instruction is given cannot pass its width:
    /// `nuw`, `nsw`.
    NoWrap(NoWrap),
    /// A field step stays in its object: `inbounds`.
    FieldInBounds,
    /// The cell of an array is in the array, at an index read unsigned:
    /// `inbounds nuw`.
    ElementInBounds,
    /// The values a scalar a function takes holds: `noundef`, `range`,
    /// `nonnull`.
    Scalar(MachineType, ScalarFacts),
    /// What is known of a function: `mustprogress`, `willreturn`.
    Function(FunctionFacts),
    /// A function does not unwind, as the language has no unwinding and
    /// clang writes of every C function: `nounwind`.
    NoUnwind,
}

impl Facts {
    /// The default of a switch at the end of the block `block`, whose
    /// cases are every number its value holds (`End::Switch`): a block
    /// no path reaches, so that LLVM knows the numbers the value holds;
    /// where the facts are not written, the block `last` of its last
    /// case. The label, and the text of the block it adds, which follows
    /// the switch.
    pub(super) fn every_case(self, block: usize, last: usize) -> (String, String) {
        match self {
            Self::Written => (
                format!("none{block}"),
                format!("\nnone{block}:\n  unreachable"),
            ),
            Self::Unwritten => (format!("b{last}"), String::new()),
        }
    }

    /// The line that tells LLVM a condition holds where it stands, of a
    /// proof in scope; none where the facts are not written.
    pub(super) fn assumption(self, condition: &str) -> Option<String> {
        (self == Self::Written).then(|| format!("  call void @llvm.assume(i1 {condition})"))
    }

    /// The text of a fact, each name with a space before it; none where
    /// the facts are not written.
    pub(super) fn text(self, fact: Fact) -> String {
        if self == Self::Unwritten {
            return String::new();
        }
        match fact {
            Fact::NoWrap(no_wrap) => match (no_wrap.unsigned, no_wrap.signed) {
                (true, true) => " nuw nsw",
                (true, false) => " nuw",
                (false, true) => " nsw",
                (false, false) => "",
            }
            .to_owned(),
            Fact::FieldInBounds => " inbounds".to_owned(),
            Fact::ElementInBounds => " inbounds nuw".to_owned(),
            Fact::Scalar(machine_type, facts) => scalar(machine_type, facts),
            Fact::Function(facts) => {
                let mut text = String::new();
                if facts.progress {
                    text.push_str(" mustprogress");
                }
                if facts.returns {
                    text.push_str(" willreturn");
                }
                text
            }
            Fact::NoUnwind => " nounwind".to_owned(),
        }
    }
}

fn scalar(machine_type: MachineType, facts: ScalarFacts) -> String {
    let mut attributes = String::new();
    if facts.defined {
        attributes.push_str(" noundef");
    }
    let Some(range) = facts.range else {
        return attributes;
    };
    let holds_zero = if range.low <= range.high {
        range.low == 0
    } else {
        true
    };
    match machine_type {
        MachineType::Integer(width) => {
            let end = range.high.wrapping_add(1) & width.highest();
            if end != range.low {
                let _ = write!(
                    attributes,
                    " range({} {}, {})",
                    type_text(machine_type),
                    literal(range.low, width),
                    literal(end, width)
                );
            }
        }
        MachineType::Address if !holds_zero => attributes.push_str(" nonnull"),
        MachineType::Address
        | MachineType::Byte
        | MachineType::Float(_)
        | MachineType::Vector { .. }
        | MachineType::Code
        | MachineType::Condition => {}
    }
    attributes
}

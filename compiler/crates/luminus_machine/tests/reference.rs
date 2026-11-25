//! The reference: the programs the model's search runs, and what the
//! model says of each (`reference/README.md`). The engine must end each
//! as the model does, and count what the model counts.

#[path = "reference/read.rs"]
#[expect(
    dead_code,
    reason = "the runs are read by the language of the reference, written once the engine's interface lands"
)]
mod read;

use read::{Ending, Mark, Verdict};

/// Every program reads, has its model, and its mark is what the model
/// says of block 0: the files are one reference, and a program and its
/// model never drift apart.
#[test]
fn every_program_has_its_model() {
    let cases = match read::cases() {
        Ok(cases) => cases,
        Err(errors) => panic!("the reference does not read:\n{}", errors.join("\n")),
    };
    assert!(cases.len() >= 190, "{} programs read", cases.len());
    let mut differing = Vec::new();
    for case in &cases {
        let block = match &case.model.ending {
            Ending::Fault(_) => None,
            Ending::Ends { verdicts, .. } => verdicts.iter().find(|(b, _)| *b == 0).map(|(_, v)| v),
        };
        let agrees = match (&case.program.mark, block) {
            (Mark::Fault, None) => true,
            (Mark::Answer(expected), Some(Verdict::Answer(found))) => expected == found,
            (Mark::Refused, Some(Verdict::Refused | Verdict::RefusedBy(_))) => true,
            (Mark::Undecided, Some(Verdict::Undecided)) => true,
            _ => false,
        };
        if !agrees {
            differing.push(format!(
                "{}: marked {:?}, the model ends {:?}",
                case.path.display(),
                case.program.mark,
                case.model.ending
            ));
        }
    }
    assert!(
        differing.is_empty(),
        "marks the model does not keep:\n{}",
        differing.join("\n")
    );
}

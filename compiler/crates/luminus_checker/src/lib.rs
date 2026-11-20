//! The checker: the rules of the language as features of the machine
//! (`luminus_machine`), one construct to a file (`features/`). The design
//! is `scratchpad/kernel-on-machine/design.md`.
//!
//! A block is admitted by asking the machine whether it stands: each
//! member is a question, and each term a question of its form (`Infer`,
//! `Check`), whose rule asks the questions of its parts. What the rules
//! share is the world (`world.rs`): the block, and the store of values,
//! which only grows (`values.rs`). Evaluation and conversion are plain
//! functions of it (`evaluate.rs`, `convert.rs`): numbers as values and
//! the calls computed on them (`number_values.rs`, `declared.rs`), and
//! the conversion of numbers by linear forms (`arithmetic.rs`); what is
//! chosen at compile time and the normal form a computed part comes to
//! (`compile_time.rs`); the levels
//! of the blocks read (`universes.rs`), and the table of the block's own,
//! found from what the rules told as facts of the engine (`table.rs`,
//! `features/levels.rs`); what an `Equal` stands for and
//! how a `cast` computes (`equality.rs`); what is known of a value with no
//! type inferred, which the irrelevance of proofs reads
//! (`propositions.rs`); and the rules of computation a block states
//! (`computation.rs`). A decided hole is read into a problem of
//! arithmetic (`reading.rs`) that its certificate refutes
//! (`certificate.rs`).

#![feature(coroutines, coroutine_clone, coroutine_trait)]

mod arithmetic;
mod cells;
pub mod certificate;
mod compile_time;
mod computation;
mod convert;
mod declared;
mod describe;
mod equality;
mod evaluate;
mod features;
#[cfg(test)]
mod known_blocks;
mod layout;
mod number_values;
mod propositions;
mod questions;
mod reading;
mod rep;
mod table;
mod unify;
mod universes;
mod values;
mod waiting;
mod world;

use luminus_machine::{Ending, Machine};
use luminus_rules::{NothingIn, Rules as _, asked};
use luminus_terms::Block;

use crate::features::block::Came;
use crate::features::block::{AdmitBlock, Blocks};
use crate::features::levels::Settled;
use crate::features::{
    block, casts, constants, copies, decided, declarations, functions, known, levels, matches,
    memory, mentions, numbers, properties, sequences, sorts, tuples, typing, variables,
};
use crate::questions::{
    ApForm, ApplicationForm, ArrayForm, CastForm, CutForm, DecidedForm, FieldForm, FunctionForm,
    FunctionTypeForm, ListForm, MatchForm, MendForm, MentionForm, NumberForm, OffsetForm,
    ProjectionForm, SequenceForm, SizedForm, SortForm, TupleForm, TupleTypeForm, Typing,
    VariableForm,
};

pub use crate::table::Table;
pub use crate::world::{Fault, World, Wrong};

/// What the checker says of a block.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Verdict {
    Admitted,
    Refused(Fault),
    /// The machine refused for a reason of its own.
    Stopped,
}

/// Whether `block` stands.
#[must_use]
pub fn admit(block: &Block) -> Verdict {
    admit_described(block).0
}

/// Whether `block` stands, and what its fault says written out.
#[must_use]
pub fn admit_described(block: &Block) -> (Verdict, String) {
    let (verdict, described, _) = admit_stating(block);
    (verdict, described)
}

/// Whether `block` stands, what its fault says written out, and the table
/// of its levels where it stands, for `Table::state` to write into it.
#[must_use]
pub fn admit_stating(block: &Block) -> (Verdict, String, Option<Table>) {
    let _sets = table::Sets::begin();
    let mut world = World::new(block);
    let language = NothingIn::new()
        .fact::<table::LevelsTold>()
        .fact::<levels::HowChosen>()
        .fact::<levels::Joined>()
        .fact::<block::Outcome>()
        .feature::<Typing, _>(|typing| typing.rule(typing::unread).rule(typing::check_by_type))
        .feature::<Blocks, _>(|blocks| {
            blocks
                .rule(block::admit_block)
                .rule(block::members)
                .rule(block::walk)
                .rule(block::declare)
                .rule(block::define)
        })
        .feature::<copies::Copies, _>(|feature| feature.rule(copies::copied))
        .feature::<constants::Constants, _>(|feature| feature.rule(constants::computed))
        .feature::<layout::Layouts, _>(|feature| feature.rule(layout::laid_out))
        .feature::<levels::Levels, _>(|feature| {
            feature
                .rule(levels::fields_fit)
                .rule(levels::settle)
                .rule(levels::is_one)
                .rule(levels::together)
                .rule(levels::joining)
                .rule(levels::holding)
        })
        .feature::<known::KnownNames, _>(|feature| feature.rule(known::stated_known))
        .feature::<declarations::Declarations, _>(|feature| feature.rule(declarations::shape))
        .feature::<variables::Variables, _>(|feature| {
            feature.rule_for::<VariableForm, _, _, _>(variables::infer_variable)
        })
        .feature::<mentions::Mentions, _>(|feature| {
            feature.rule_for::<MentionForm, _, _, _>(mentions::infer_mention)
        })
        .feature::<sorts::Sorts, _>(|feature| {
            feature.rule_for::<SortForm, _, _, _>(sorts::infer_sort)
        })
        .feature::<functions::Functions, _>(|feature| {
            feature
                .rule_for::<FunctionTypeForm, _, _, _>(functions::infer_function_type)
                .rule_for::<FunctionForm, _, _, _>(functions::check_function)
                .rule_for::<ApplicationForm, _, _, _>(functions::infer_application)
        })
        .feature::<matches::Matches, _>(|feature| {
            feature.rule_for::<MatchForm, _, _, _>(matches::infer_match)
        })
        .feature::<sequences::Sequences, _>(|feature| {
            feature
                .rule_for::<SequenceForm, _, _, _>(sequences::infer_sequence)
                .rule_for::<SequenceForm, _, _, _>(sequences::check_sequence)
        })
        .feature::<numbers::Numbers, _>(|feature| {
            feature
                .rule_for::<NumberForm, _, _, _>(numbers::infer_number)
                .rule_for::<OffsetForm, _, _, _>(numbers::infer_number)
                .rule_for::<ListForm, _, _, _>(numbers::infer_list)
        })
        .feature::<decided::Decided, _>(|feature| {
            feature.rule_for::<DecidedForm, _, _, _>(decided::infer_decided)
        })
        .feature::<properties::Properties, _>(|feature| {
            feature
                .rule(properties::of_type)
                .rule(properties::fits)
                .rule(properties::positivity::constructed)
                .rule(properties::proofs::reads_proof)
                .rule(properties::stated::stated)
        })
        .feature::<casts::Casts, _>(|feature| {
            feature
                .rule_for::<CastForm, _, _, _>(casts::infer_cast)
                .rule_for::<ApForm, _, _, _>(casts::infer_ap)
        })
        .feature::<memory::Memory, _>(|feature| {
            feature
                .rule(memory::outer_type)
                .rule_for::<FieldForm, _, _, _>(memory::infer_field)
                .rule_for::<ArrayForm, _, _, _>(memory::infer_array)
                .rule_for::<SizedForm, _, _, _>(memory::infer_sized)
        })
        .feature::<memory::cut::Cut, _>(|feature| {
            feature
                .rule_for::<CutForm, _, _, _>(memory::cut::infer_cut)
                .rule_for::<MendForm, _, _, _>(memory::cut::infer_mend)
        })
        .feature::<tuples::Tuples, _>(|feature| {
            feature
                .rule_for::<TupleTypeForm, _, _, _>(tuples::infer_tuple_type)
                .rule_for::<TupleForm, _, _, _>(tuples::check_tuple)
                .rule_for::<ProjectionForm, _, _, _>(tuples::infer_projection)
        });
    let came = {
        let mut machine = Machine::conduct(language, &world, &[asked(AdmitBlock)]);
        let ending = machine.run(u64::MAX);
        match (ending, machine.verdict(asked(AdmitBlock))) {
            // What the block came to, told where it stood.
            (Ending::Done, Some(Ok(_))) => machine
                .root_facts()
                .into_iter()
                .find_map(|(fact, came)| match fact {
                    luminus_machine::Fact::Owned { kind, .. }
                        if kind == std::any::TypeId::of::<block::Outcome>() =>
                    {
                        Some(<Came as luminus_rules::Value>::of(came).0.map_err(Some))
                    }
                    _ => None,
                })
                .unwrap_or(Err(None)),
            (_, Some(Err(refusal))) => Err(Some(refusal)),
            _ => Err(None),
        }
    };
    match came {
        Ok(Settled(table)) => {
            let table = std::mem::take(&mut world.tables)
                .into_values()
                .swap_remove(table.index());
            (Verdict::Admitted, String::new(), Some(table))
        }
        Err(Some(refusal)) => match world.fault_of(refusal) {
            Some(fault) => (Verdict::Refused(fault), world.describe(fault), None),
            None => (Verdict::Stopped, format!("{refusal:?}"), None),
        },
        Err(None) => (Verdict::Stopped, String::new(), None),
    }
}

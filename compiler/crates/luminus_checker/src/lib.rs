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
//! (`compile_time.rs`); the levels of the blocks read (`universes.rs`),
//! and the table of the block's own, found from what its rules told it,
//! read whole (`table.rs`); what an `Equal` stands for and how a `cast`
//! computes (`equality.rs`); what is known of a value with no
//! type inferred, which the irrelevance of proofs reads
//! (`propositions.rs`); and the rules of computation a block states
//! (`computation.rs`). A decided hole is read into a problem of
//! arithmetic (`reading.rs`) that its certificate refutes
//! (`certificate.rs`).
//!
//! The terms a value reads are those of a source (`sources.rs`): the
//! block in work, a block it imports, or the store of terms that grows,
//! whose terms may mention holes of the engine. A declaration is read
//! through one read, which waits, where the elaborator writes the block
//! as its try runs, on the fact of the member it reads
//! (`member_facts.rs`). A value waits on a hole,
//! and conversion that meets one requires `Unify` (`holes.rs`); the
//! checker gives `Unify` no rule and fills no hole. What the elaborator
//! needs to solve one it reads here: the reader and the store of values
//! (`Reader`, `Store`), weak heads, evaluation, a hole read once told,
//! the building of a context, and a level or a mention written back as
//! a term, the inverse of evaluating it (`written.rs`); and what a field
//! of an instance of the table holds, the member an operator is written
//! as (`instances.rs`).

#![feature(coroutines, coroutine_clone)]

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
mod holes;
mod instances;
#[cfg(test)]
mod known_blocks;
mod layout;
mod measure;
mod member_facts;
mod number_values;
mod propositions;
mod questions;
mod reading;
mod rep;
mod sources;
mod table;
mod unify;
mod universes;
mod values;
mod waiting;
mod world;
mod written;

use luminus_machine::{Counts, Ending, Failure, Machine};
use luminus_rules::{NothingIn, Order, Refusal, Rules as _, posed};
use luminus_structures::{GrowingStack, Stacks, deeper};
use luminus_terms::Block;

use crate::features::{
    actions, answers, block, casts, constants, conversion, copies, decided, declarations,
    functions, known, levels, matches, memory, mentions, numbers, properties, sequences, sorts,
    tuples, typing, variables,
};
use crate::questions::{
    ApForm, ApplicationForm, ArrayForm, CastForm, CutForm, DecidedForm, FieldForm, FunctionForm,
    FunctionTypeForm, ListForm, MatchForm, MendForm, MentionForm, NumberForm, OffsetForm,
    ProjectionForm, SequenceForm, SizedForm, SortForm, TupleForm, TupleTypeForm, VariableForm,
};
use crate::table::LevelsTold;

pub use crate::convert::Comparison;
pub use crate::evaluate::{Reader, Reading};
pub use crate::features::actions::{ActionTold, ActionsToldSet, actions_told};
pub use crate::features::answers::typed;
pub use crate::features::answers::{Hold, held_at};
pub use crate::features::block::{
    BlockEnds, Blocks, Declare, Define, ElaborateBlock, Elaborated, MemberPart, Settled,
    levels_settled,
};
pub use crate::features::conversion::{Conversion, Converts, Unify, unify_rigid};
pub use crate::features::decided::{Arithmetic, GoalRead, atoms_read, goal_read, reads_a_goal};
pub use crate::features::functions::{FoundKind, KindAt, KindRead, kind_read};
pub use crate::features::properties::inside::MarkInside;
pub use crate::features::sequences::{Gives, binding_gives};
pub use crate::features::taking_apart::{Branching, Former, branching, branchings, taken_former};
pub use crate::features::tuples::{Fielded, Fields, TupleExpected, fielded, tuple_expected};
pub use crate::features::typing::{
    CalleeBinders, CalleeType, Played, binder_slot, builds_erased, callee_default, callee_type,
    kind_of, played_at, same_solutions, type_former, typed_alone, value_at,
};
pub use crate::features::uses::Uses;
pub use crate::holes::{Binding, HeadOfSolution, Holes, Scope, SolutionNode, Solved, SolvedHead};
pub use crate::instances::{Holds, field_held};
pub use crate::member_facts::{DeclarationPart, MemberFact, Told};
pub use crate::number_values::{NumberType, fits as fits_word};
pub use crate::questions::{Check, Count, CountAsked, Infer, Typing, TypingQuestion, UnknownForm};
pub use crate::sources::SourceTerms;
pub use crate::table::Table;
pub use crate::values::{
    AtItsHead, Closure, Elimination, Environment, FunctionKind, Global, Head, HolesThrough,
    Instance, Learned, Node, ReadUnder, Refinements, Source, Spine, Store, Value, Values, Waiting,
    WeakHead,
};
pub use crate::waiting::{Renaming, for_words, passed};
pub use crate::world::{
    Asked, Clock, Context, EntriesWrong, Fault, Standing, Statings, TokenPlace, Typed, World, Wrong,
};
pub use luminus_terms::GrowingTerms;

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

/// Whether `block` stands, and what its fault says written out: its
/// terms, and the facts about levels they need against the ranks it
/// states.
#[must_use]
pub fn admit_described(block: &Block) -> (Verdict, String) {
    let (verdict, described, _) = admit_stating(block);
    (verdict, described)
}

/// Whether `block` stands, what its fault says written out, and the table
/// of its levels where it stands: what its rules need of them, at the
/// ranks it states, for `Table::state` to write into it.
#[must_use]
pub fn admit_stating(block: &Block) -> (Verdict, String, Option<Table>) {
    admit_on_a_stack(block, false)
}

/// States in `block`, written by hand, the table of levels the least
/// ranks give what its rules need, where it stands: whoever writes a
/// block by hand proposes its table so, as the elaborator does for the
/// blocks it writes (`table.rs`, `settle`).
///
/// # Errors
///
/// What the check says of a block that does not stand, which is left as
/// it was.
pub fn with_levels(block: &mut Block) -> Result<(), (Verdict, String)> {
    match admit_on_a_stack(block, true) {
        (Verdict::Admitted, _, Some(table)) => {
            table.state(block);
            Ok(())
        }
        (verdict, described, _) => Err((verdict, described)),
    }
}

/// The check of `block`, which finds its ranks where `proposes`: one
/// level of a walk, run in place where its thread has room, and on a
/// stack of its own where it has none, so that each run of a rule, which
/// nests on a walk of its own (`luminus_rules`, `runs.rs`), does not
/// cross to another stack at each of its levels.
fn admit_on_a_stack(block: &Block, proposes: bool) -> (Verdict, String, Option<Table>) {
    let stacks = Stacks::default();
    let mut stack = GrowingStack::new(stacks.first, stacks);
    deeper(
        &mut stack,
        |stack| stack,
        |_| admit_with_room(block, proposes),
    )
    .unwrap_or_else(|| {
        (
            Verdict::Stopped,
            "no stack could be started".to_owned(),
            None,
        )
    })
}

/// The fault of a block refused is the first conflict its check meets in
/// the order of the source (`language/errors.md`, What a run reports): a
/// block refused is checked again with its try in that order, which takes
/// the same verdict, and its fault is what that check met.
fn admit_with_room(block: &Block, proposes: bool) -> (Verdict, String, Option<Table>) {
    let start = std::time::Instant::now();
    let counted = luminus_structures::thread_counts();
    let world_in = |order| match proposes {
        true => World::proposing(block, order),
        false => World::new(block, order),
    };
    let (mut said, counts, steps) = check(&world_in(Order::Any));
    if let Verdict::Refused(_) = said.0 {
        said = match check(&world_in(Order::Source)).0 {
            refused @ (Verdict::Refused(_), _, _) => refused,
            (other, described, _) => (
                Verdict::Stopped,
                format!("refused in one order, {other:?} in the source's: {described}"),
                None,
            ),
        };
    }
    let ended = luminus_structures::thread_counts();
    let spent = (ended.0 - counted.0, ended.1 - counted.1);
    measure::measure(counts, steps, start.elapsed(), spent);
    said
}

/// What the machine says of the block, and the table its try read, with
/// the counts of its run.
fn check(world: &World<'_>) -> ((Verdict, String, Option<Table>), Counts, u64) {
    let block = world.admitting();
    let mut machine = Machine::conduct(language(), world, &[posed(block)]);
    let ending = machine.run(u64::MAX);
    let refused = |fault: Fault| (Verdict::Refused(fault), world.describe(fault), None);
    let said = match (ending, machine.verdict(posed(block))) {
        // A rule told the set of the levels after the block read it whole:
        // a defect of the checker, not of the block.
        (Ending::Faulted, _) => (Verdict::Stopped, format!("{:?}", machine.fault()), None),
        (Ending::Done, Some(Ok(answer))) => {
            let Settled(table) = Settled::of(answer);
            let table = world.tables.get(table).clone();
            (Verdict::Admitted, String::new(), Some(table))
        }
        (_, Some(Err(refusal))) => match world.fault_of(met(&machine, refusal)) {
            Some(fault) => refused(fault),
            None => (Verdict::Stopped, format!("{refusal:?}"), None),
        },
        _ => (Verdict::Stopped, String::new(), None),
    };
    (said, machine.counts(), machine.steps_taken())
}

/// The rules of the language, one feature to a file. The checker gives
/// no rule to `Unify` (`features/conversion.rs`): a language that reads
/// holes lists these lifted (`luminus_rules::Rules::lifted`) and adds its
/// own.
pub fn language<'w, 'b: 'w>() -> impl luminus_rules::Rules<'w, World<'b>> {
    NothingIn::new()
        .whole_fact::<LevelsTold>()
        .whole_fact::<actions::ActionsTold>()
        .fact::<actions::ActionsStated>()
        .fact::<member_facts::MemberFact>()
        .feature::<Typing, _>(|typing| {
            typing
                .answer(typing::unread)
                .answer(typing::check_by_type)
                .answer(answers::count)
        })
        .feature::<Conversion, _>(|feature| feature.answer(conversion::converts))
        .feature::<Blocks, _>(|blocks| {
            blocks
                .block(block::admit_block)
                .answer(block::declare)
                .answer(block::define)
                .answer(block::block_ends)
        })
        .feature::<copies::Copies, _>(|feature| feature.answer(copies::copied))
        .feature::<constants::Constants, _>(|feature| feature.answer(constants::computed))
        .feature::<layout::Layouts, _>(|feature| feature.answer(layout::laid_out))
        .feature::<levels::Levels, _>(|feature| feature.answer(levels::fields_fit))
        .feature::<known::KnownNames, _>(|feature| feature.answer(known::stated_known))
        .feature::<declarations::Declarations, _>(|feature| feature.answer(declarations::shape))
        .feature::<variables::Variables, _>(|feature| {
            feature.answer_for::<VariableForm, _, _, _>(variables::infer_variable)
        })
        .feature::<mentions::Mentions, _>(|feature| {
            feature.answer_for::<MentionForm, _, _, _>(mentions::infer_mention)
        })
        .feature::<sorts::Sorts, _>(|feature| {
            feature.answer_for::<SortForm, _, _, _>(sorts::infer_sort)
        })
        .feature::<functions::Functions, _>(|feature| {
            feature
                .answer_for::<FunctionTypeForm, _, _, _>(functions::infer_function_type)
                .answer_for::<FunctionForm, _, _, _>(functions::check_function)
                .answer_for::<ApplicationForm, _, _, _>(functions::infer_application)
                .answer_for::<ApplicationForm, _, _, _>(functions::check_application)
        })
        .feature::<matches::Matches, _>(|feature| {
            feature
                .answer_for::<MatchForm, _, _, _>(matches::infer_match)
                .answer_for::<MatchForm, _, _, _>(matches::check_match)
        })
        .feature::<sequences::Sequences, _>(|feature| {
            feature
                .answer_for::<SequenceForm, _, _, _>(sequences::infer_sequence)
                .answer_for::<SequenceForm, _, _, _>(sequences::check_sequence)
        })
        .feature::<numbers::Numbers, _>(|feature| {
            feature
                .answer_for::<NumberForm, _, _, _>(numbers::infer_number)
                .answer_for::<OffsetForm, _, _, _>(numbers::infer_number)
                .answer_for::<ListForm, _, _, _>(numbers::infer_list)
        })
        .feature::<decided::Decided, _>(|feature| {
            feature.answer_for::<DecidedForm, _, _, _>(decided::infer_decided)
        })
        .feature::<properties::Properties, _>(|feature| {
            feature
                .answer(properties::of_type)
                .answer(properties::fits)
                .answer(properties::inside::mark_inside)
                .answer(properties::positivity::constructed)
                .answer(properties::positivity::positive)
                .answer(properties::proofs::reads_proof)
                .answer(properties::stated::stated)
        })
        .feature::<casts::Casts, _>(|feature| {
            feature
                .answer_for::<CastForm, _, _, _>(casts::infer_cast)
                .answer_for::<ApForm, _, _, _>(casts::infer_ap)
        })
        .feature::<memory::Memory, _>(|feature| {
            feature
                .answer(memory::outer_type)
                .answer_for::<FieldForm, _, _, _>(memory::infer_field)
                .answer_for::<ArrayForm, _, _, _>(memory::infer_array)
                .answer_for::<SizedForm, _, _, _>(memory::infer_sized)
        })
        .feature::<memory::cut::Cut, _>(|feature| {
            feature
                .answer_for::<CutForm, _, _, _>(memory::cut::infer_cut)
                .answer_for::<MendForm, _, _, _>(memory::cut::infer_mend)
        })
        .feature::<tuples::Tuples, _>(|feature| {
            feature
                .answer_for::<TupleTypeForm, _, _, _>(tuples::infer_tuple_type)
                .answer_for::<TupleForm, _, _, _>(tuples::check_tuple)
                .answer_for::<ProjectionForm, _, _, _>(tuples::infer_projection)
        })
}

/// What refused the block: a conflict, where a requirement met it, is the
/// refusal the question it required gave (`features/conversion.rs`),
/// which the engine logs and no rule sees.
fn met<'w, W: luminus_rules::Runs + 'w, R: luminus_rules::Rules<'w, W>>(
    machine: &Machine<'w, W, R>,
    refusal: Refusal,
) -> Refusal {
    if refusal != Refusal::Reason(Reason::Conflicted) {
        return refusal;
    }
    machine
        .failures()
        .iter()
        .find_map(|(_, failure)| match failure {
            Failure::Unmet {
                given: Err(given), ..
            } => Some(*given),
            _ => None,
        })
        .unwrap_or(refusal)
}

//! What a check of a block cost, written where the variable
//! `LUMINUS_MEASURE` names a file: a line for each block the checker
//! checks, beside the line the kernel writes of each block it admits
//! (`luminus_kernel`, `oracle/measure.rs`). The line is `measure`, then
//! a field for each count, `name=number`, by tabs:
//!
//! - `rules_run`, `taken_from_memory`, `rounds`, `rounds_again`,
//!   `answered_at_once`: questions asked, as the machine counts them
//!   (`luminus_machine::Counts`);
//! - `steps`: the machine's steps;
//! - `computations`, `stopped`, `taken_again`, `steps_again`:
//!   computations run, those that stopped at a question, the steps of a
//!   rule taken again from their start, and the steps of computation a
//!   run that takes up a stop runs before it is back where it stopped
//!   (`waiting.rs`, `Computed`);
//! - `microseconds`: the check's time, from the world made to the
//!   verdict;
//! - `instructions`, `cycles`: what the thread retired over the check
//!   (`luminus_structures::thread_counts`), with the levels it ran on a
//!   stack grown (`deeper`);
//! - `crossings_so_far`: the levels that crossed to a stack grown, over
//!   the process, when the line was written;
//! - `again_runs`, `again_instructions`: the runs of computations after
//!   their first stop, and the instructions they took (`waiting.rs`).
//!
//! The totals of a run, with the programs net as the example:
//!
//! ```text
//! LUMINUS_MEASURE=/tmp/measure cargo test -p luminus_cli --test programs -- net=programs
//! awk -F'\t' '$1 == "measure" { blocks++; for (i = 2; i <= NF; i++) { split($i, f, "="); total[f[1]] += f[2] } }
//!   END { print "blocks", blocks; for (n in total) print n, total[n] }' /tmp/measure
//! ```

use std::io::Write as _;
use std::time::Duration;

use luminus_machine::Counts;

use crate::World;

/// Writes what the check of a block cost, where a file is named.
pub(crate) fn measure(
    counts: Counts,
    steps: u64,
    world: &mut World<'_>,
    time: Duration,
    (instructions, cycles): (u64, u64),
) {
    luminus_structures::probe::flush();
    let Some(path) = std::env::var_os("LUMINUS_MEASURE") else {
        return;
    };
    let Counts {
        rules_run,
        taken_from_memory,
        rounds,
        rounds_again,
        answered_at_once,
    } = counts;
    let computed = &mut world.computed;
    let line = format!(
        "measure\trules_run={rules_run}\ttaken_from_memory={taken_from_memory}\t\
         rounds={rounds}\trounds_again={rounds_again}\tanswered_at_once={answered_at_once}\t\
         steps={steps}\tcomputations={}\tstopped={}\ttaken_again={}\tsteps_again={}\t\
         microseconds={}\tinstructions={instructions}\tcycles={cycles}\tcrossings_so_far={}\t\
         again_runs={}\tagain_instructions={}\tstops_layout={}\tstops_property={}\tstops_read_again={}\twaited_in_place={}\twaited_taken_again={}\tstops_at={:?}\ttrials={}\ttrials_unlike={}\tcopies={}\n",
        computed.computations.total(),
        computed.stopped.total(),
        computed.taken_again.total(),
        computed.steps_again.total(),
        time.as_micros(),
        luminus_structures::CROSSINGS.load(std::sync::atomic::Ordering::Relaxed),
        computed.again_runs.total(),
        computed.again_instructions.total(),
        computed.stops_layout.total(),
        computed.stops_property.total(),
        computed.stops_read_again.total(),
        computed.waited_in_place.total(),
        computed.waited_taken_again.total(),
        computed.stops_at.each_mut().map(|tally| tally.total()),
        computed.trials.total(),
        computed.trials_unlike.total(),
        crate::pausable::copies_taken(),
    );
    if let Ok(mut file) = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
    {
        let _ = file.write_all(line.as_bytes());
    }
}

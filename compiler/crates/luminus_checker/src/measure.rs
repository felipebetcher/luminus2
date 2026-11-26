//! What a check of a block cost, written where the variable
//! `LUMINUS_MEASURE` names a file: a line for each block the checker
//! checks, beside the line the kernel writes of each block it admits
//! (`luminus_kernel`, `oracle/measure.rs`). The line is `measure`, then
//! a field for each count, `name=number`, by tabs:
//!
//! - `rules_run`, `rounds`, `rounds_again`, `answered_at_once`: questions
//!   asked; `meetings`, `equation_tasks`, `part_holes`, `barriers`: classes
//!   met, runs of the language's equation, holes made as parts of an
//!   imitation and decisions at a barrier, as the machine counts them
//!   (`luminus_machine::Counts`); `trials_opened`, `trial_depths`,
//!   `deepest_trial`: the trials the machine opened, how many trials each
//!   was inside, itself counted, summed, and the most;
//! - `steps`: the machine's steps;
//! - `runs`, `pauses`, `taken_up`: the runs of rules, the pauses of
//!   them, and the runs taken up (`luminus_rules::RunMeasure`);
//! - `microseconds`: the check's time, from the world made to the
//!   verdict;
//! - `instructions`, `cycles`: what the thread retired over the check
//!   (`luminus_structures::thread_counts`), with the levels it ran on a
//!   stack grown (`deeper`);
//! - `crossings_so_far`: the levels that crossed to a stack grown, over
//!   the process, when the line was written;
//! - `trials`, `trial_instructions`: the trials of test builds, which
//!   take each pause up twice more from copies, and the instructions they
//!   took (`luminus_rules`, `driving.rs`);
//! - `parts`, `parts_with_region`, `region_bytes`, `most_region_bytes`:
//!   the parts of runs, from where each is opened or taken up to where it
//!   ends or pauses, those that froze something, the bytes they froze,
//!   and the most one froze (`luminus_rules::RegionMeasure`);
//!   `most_region_held`: the most bytes of chunks held at once, by runs
//!   in work, paused or copied;
//!   `most_part_held`, `part_held`: the most bytes one part held at once,
//!   given back as its calls ended, and how many parts held each most,
//!   as `bytes:parts` by buckets of a quarter of a power of two, each
//!   named by the fewest bytes it holds;
//! - `most_fuel_spent`: the most fuel the run of one rule spent
//!   (`luminus_rules::Runs::FUEL`).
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

/// Writes what the check of a block cost, where a file is named.
pub(crate) fn measure(
    counts: Counts,
    steps: u64,
    time: Duration,
    (instructions, cycles): (u64, u64),
) {
    let Some(path) = std::env::var_os("LUMINUS_MEASURE") else {
        return;
    };
    let Counts {
        rules_run,
        rounds,
        rounds_again,
        answered_at_once,
        meetings,
        equation_tasks,
        part_holes,
        barriers,
        trials_opened,
        trial_depths,
        deepest_trial,
    } = counts;
    let regions = luminus_rules::region_measure();
    let most_fuel_spent = crate::waiting::most_fuel_spent();
    let runs = luminus_rules::run_measure();
    let line = format!(
        "measure\trules_run={rules_run}\t\
         rounds={rounds}\trounds_again={rounds_again}\tanswered_at_once={answered_at_once}\t\
         meetings={meetings}\tequation_tasks={equation_tasks}\tpart_holes={part_holes}\t\
         barriers={barriers}\ttrials_opened={trials_opened}\ttrial_depths={trial_depths}\t\
         deepest_trial={deepest_trial}\t\
         steps={steps}\truns={}\tpauses={}\ttaken_up={}\t\
         microseconds={}\tinstructions={instructions}\tcycles={cycles}\tcrossings_so_far={}\t\
         trials={}\ttrial_instructions={}\t\
         parts={}\tparts_with_region={}\tregion_bytes={}\tmost_region_bytes={}\t\
         most_region_held={}\t\
         most_part_held={}\tpart_held={}\t\
         most_fuel_spent={most_fuel_spent}\n",
        runs.begun,
        runs.paused,
        runs.taken_up,
        time.as_micros(),
        luminus_structures::CROSSINGS.load(std::sync::atomic::Ordering::Relaxed),
        runs.trials,
        runs.trial_instructions,
        regions.parts,
        regions.parts_with_region,
        regions.bytes,
        regions.most_bytes,
        regions.most_held,
        regions.most_part_held,
        regions
            .part_held
            .iter()
            .enumerate()
            .filter(|(_, count)| **count > 0)
            .map(|(bucket, count)| format!("{}:{count}", luminus_rules::held_of_bucket(bucket)))
            .collect::<Vec<_>>()
            .join(","),
    );
    if let Ok(mut file) = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
    {
        let _ = file.write_all(line.as_bytes());
    }
}

//! Unification: what the rules call where a comparison meets an unknown,
//! the comparisons that wait, and the end of a definition.
//!
//! An unknown that stands alone, read in the environment of the scope it
//! was made in, is solved to the other side written back as a term of
//! that scope (`quote.rs`): the pattern rule of Miller for an unknown that
//! is applied to nothing, since its scope is its variables (the scope of
//! a contextual unknown, Nanevski, Pfenning and Pientka, "Contextual modal
//! type theory", 2008; Abel and Pientka, "Higher-order dynamic pattern
//! unification", 2011). An unknown of a deeper scope met on the way is
//! solved to a new one of the shallower scope, which is their pruning for
//! unknowns of scopes. Solving costs the size of the solution and nothing
//! in the scope. Anything else waits on the unknown.
//!
//! An unknown read in another environment than that of its scope, as the
//! result type of a function type whose binder was since given an
//! argument, waits on itself: solving it there is inverting the values of
//! the frames that differ, each a variable met once, and is not built.
//! The rule of a call with implicit binders leans on it: the motive of a
//! `match` applied to a constructor, and a `_` under a binder that a call
//! instantiates, are such readings.
//!
//! A comparison that waits is kept in a list threaded from the unknown it
//! waits on; solving the unknown moves the list to a queue, which the
//! driver empties after each comparison it asks. O(1) to wait and to wake;
//! a comparison is asked again once for each unknown it waited on.
//!
//! When a definition ends, each comparison still waiting is asked once
//! more with two calls of one definition compared by their arguments
//! (`language/syntax.md`, Unification), under a checkpoint; one that does
//! not come out equal is given up, with every unknown it solved. What
//! waits after that is "cannot infer" for the oldest unknown left.

use luminus_diagnostics::{Code, Message};
use luminus_kernel::{Conversion, Refusal, Shape, Value, Wrong};
use luminus_terms::Unknown;

use crate::elaboration::{Ck, Elab, Stop, Waiting, attempt, blame, give_up, keep};
use crate::names::{At, Place};
use crate::quote::{Escape, Target, quote};

/// Compares two values where the head of `flexible` is the unsolved
/// `unknown`.
pub(crate) fn flexible(
    check: &mut Ck<'_>,
    unknown: Unknown,
    flexible: Value<Unknown>,
    other: Value<Unknown>,
) -> Result<Conversion<Unknown>, Wrong> {
    let home = check.run().unknowns[unknown.index()].home;
    let (Shape::Unknown { environment, .. }, flexible) = check.shape(flexible)? else {
        // What eliminates the unknown computes once it is solved.
        return Ok(Conversion::Stuck(unknown));
    };
    if environment != home {
        return Ok(Conversion::Stuck(unknown));
    }
    let (shape, other) = check.shape(other)?;
    let other_unknown = match shape {
        Shape::Unknown {
            unknown: found,
            environment: read_in,
        } => {
            if found == unknown {
                return Ok(if read_in == environment {
                    Conversion::Equal
                } else {
                    Conversion::Stuck(unknown)
                });
            }
            (read_in == check.run().unknowns[found.index()].home).then_some(found)
        }
        _ => None,
    };
    match solve(check, unknown, other)? {
        Ok(()) => Ok(Conversion::Equal),
        Err(Escape::Wrong(wrong)) => Err(wrong),
        Err(Escape::Waits(on)) => Ok(Conversion::Stuck(on)),
        Err(Escape::OutOfScope | Escape::Occurs) => {
            // Of two unknowns the one of the deeper scope is solved.
            if let Some(found) = other_unknown
                && solve(check, found, flexible)?.is_ok()
            {
                return Ok(Conversion::Equal);
            }
            Ok(Conversion::Stuck(unknown))
        }
    }
}

/// Solves an unknown to a value, where the value is written in its scope.
/// What was done on the way is given up where it is not.
fn solve(
    check: &mut Ck<'_>,
    unknown: Unknown,
    value: Value<Unknown>,
) -> Result<Result<(), Escape>, Wrong> {
    let trial = attempt(check);
    match quote(check, value, Target::ScopeOf(unknown)) {
        Ok(term) => {
            keep(check, trial);
            check.run_mut().solve(unknown, term);
            Ok(Ok(()))
        }
        Err(escape) => {
            give_up(check, trial);
            match escape {
                Escape::Wrong(wrong) => Err(wrong),
                other => Ok(Err(other)),
            }
        }
    }
}

/// Asks that a type found fit the type expected at a place: refused where
/// they differ, kept where the answer waits on an unknown. Then asks again
/// every comparison that an unknown solved since has woken.
pub(crate) fn fits(
    check: &mut Ck<'_>,
    found: Value<Unknown>,
    expected: Value<Unknown>,
    at: At,
) -> Elab<()> {
    let place = check.run().place(at);
    compare(check, found, expected, place, None)?;
    drain(check)
}

fn compare(
    check: &mut Ck<'_>,
    found: Value<Unknown>,
    expected: Value<Unknown>,
    place: Place,
    kept: Option<u32>,
) -> Elab<()> {
    match check.fits(found, expected) {
        Ok(()) => {
            if let Some(kept) = kept {
                check.run_mut().waiting[kept as usize].done = true;
            }
            Ok(())
        }
        Err(Refusal::Stuck(unknown)) => {
            let run = check.run_mut();
            let kept = kept.unwrap_or_else(|| {
                run.waiting.push(Waiting {
                    found,
                    expected,
                    place,
                    next: None,
                    done: false,
                });
                run.waiting.len() as u32 - 1
            });
            run.wait(unknown, kept);
            Ok(())
        }
        Err(refusal) => Err(blame(check, Stop::Refusal(refusal), place.at)),
    }
}

/// Asks again each comparison that was woken, until none is.
pub(crate) fn drain(check: &mut Ck<'_>) -> Elab<()> {
    while let Some(kept) = check.run_mut().ready.pop() {
        let waiting = &check.run().waiting[kept as usize];
        if waiting.done {
            continue;
        }
        let (found, expected, place) = (waiting.found, waiting.expected, waiting.place);
        compare(check, found, expected, place, Some(kept))?;
    }
    Ok(())
}

/// Ends a definition: the comparisons that still wait are asked at last,
/// and an unknown made since `first` that has no solution cannot be
/// inferred.
pub(crate) fn finish(check: &mut Ck<'_>, first: usize) -> Elab<()> {
    drain(check)?;
    for kept in 0..check.run().waiting.len() {
        let waiting = &check.run().waiting[kept];
        if waiting.done {
            continue;
        }
        let (found, expected, place) = (waiting.found, waiting.expected, waiting.place);
        let trial = attempt(check);
        match check.convert_at_last(found, expected) {
            Ok(Conversion::Equal) => {
                keep(check, trial);
                check.run_mut().waiting[kept].done = true;
                drain(check)?;
            }
            Ok(Conversion::Stuck(_)) => give_up(check, trial),
            Ok(Conversion::Different) => {
                give_up(check, trial);
                return Err(blame(check, Wrong::Mismatch.into(), place.at));
            }
            Err(wrong) => {
                give_up(check, trial);
                return Err(blame(check, wrong.into(), place.at));
            }
        }
    }
    let run = check.run_mut();
    let unsolved = (first..run.unknowns.len()).find(|index| {
        let entry = &run.unknowns[*index];
        !entry.dead && run.builder.solution(entry.unknown).is_none()
    });
    match unsolved {
        Some(index) => {
            let at = run.unknowns[index].place.at;
            Err(run.error(
                Code::CannotInfer,
                at,
                Message::new("nothing fixes what stands here"),
            ))
        }
        None => Ok(()),
    }
}

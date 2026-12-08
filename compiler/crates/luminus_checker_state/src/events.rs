//! The events of a form read against the order the text gives them.
//!
//! Some sentences of `language/` order two things that happen as one
//! form is read, neither of which is a part of the source: the end of a
//! scrutinee's statement and the rows that take it apart, the result a
//! call meets and its entries. The walk is code, one function for each
//! form, and keeps that order by how it is written; nothing in it reads
//! this table. Under `Tuning::events` the walk logs each event with the
//! node of its form (`checker.rs`, `happened`), and an event logged after one the table
//! puts after it is said as a fault of the compiler, which the runner
//! finds as a difference from the check as written. Each row cites its
//! sentence.
//!
//! The log is the statement's (`Unknowns`): it starts empty with each
//! statement, and an attempt given up takes back what it logged. A form
//! may be read more than once in a statement, and the text orders the
//! events of one reading: each begins with `Event::Begins`.
//!
//! Time: nothing where the tuning does not read the events; otherwise
//! O(the events of the statement) for each event logged.

use luminus_abstract_syntax::Node;

/// A thing that happens as a form is read, ordered by a sentence of the
/// text against another (`ORDER`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Event {
    /// A reading of the form begins. A form may be read more than once in
    /// a statement (a call inferred, then checked at a type; one that
    /// waited, read again), and the text orders the events of one
    /// reading: those of a reading before it are not read against it.
    Begins,
    /// The statement of a scrutinee, or of the value of a binding by a
    /// pattern, ended (`luminus_checker`, `matches.rs`,
    /// `scrutinee_walked`).
    ScrutineeEnded,
    /// The rows take the scrutinee apart (`matches.rs`, `case_on`).
    RowsTake,
    /// The place of a call met its result (`luminus_checker_tokens`,
    /// `checked.rs`, `result_met`).
    ResultMet,
    /// An entry of a call was checked at its binder (`luminus_checker`,
    /// `entries.rs`, `argument`).
    EntryChecked,
}

/// One order of the text: `first` happens before `then`, of one form.
struct Order {
    first: Event,
    then: Event,
    text: &'static str,
}

/// The orders the text gives the events of a form.
const ORDER: &[Order] = &[
    Order {
        first: Event::ScrutineeEnded,
        then: Event::RowsTake,
        text: "syntax.md, `match`, The scrutinee: \"what its statement fixes where it ends is \
               fixed before the rows take it apart\"",
    },
    Order {
        first: Event::ResultMet,
        then: Event::EntryChecked,
        text: "proofs.md, Equal types: \"The place of a call meets its result before its \
               entries are checked\"",
    },
];

/// Logs `event` of the form at `node` in `log`, the events of its
/// statement, and gives the sentence of the order it breaks where the
/// table puts an event logged before it of the same reading of the form
/// after it (`checker.rs`, `happened`).
pub(crate) fn logged(
    log: &mut Vec<(Node, Event)>,
    node: Node,
    event: Event,
) -> Option<&'static str> {
    // The events of this reading of the form, the last first.
    let out = log
        .iter()
        .rev()
        .filter(|&&(logged, _)| logged == node)
        .map(|&(_, before)| before)
        .take_while(|&before| before != Event::Begins)
        .find_map(|before| {
            ORDER
                .iter()
                .find(|order| order.first == event && order.then == before)
        });
    log.push((node, event));
    out.map(|order| order.text)
}

//! What a walk left in the log (`WalkLeft`), and why a lambda begun and
//! ended in a walk is read after it only where a walk taken up later
//! stands in it.
//!
//! Time: O(1) to compare; `CountKept::logged_since` reads the lambdas the
//! walk began. Space: none.

/// What a walk left in the log that a reader reads after it
/// (`CountKept::logged_since`): in an erased position, where no use is
/// counted, a capture and the tokens of a tracked function's body are
/// still logged (`captured`, `function_begins`).
///
/// A lambda the walk began is read after it only where a walk taken up
/// later stands in it. Each reader of the record of a lambda
/// (`lambdas`) finds it by its number, from one of three places:
/// - the innermost lambda open, `walk.lambda()`: a capture (`captured`),
///   whether a mention may capture (`may_capture_here`), the result
///   given (`lambda_result`), a lambda begun inside (`lambda_begins`), a
///   lambda ended (`lambda_ends`), a walk taken up later noted
///   (`lambda_waited`);
/// - the lambdas around it, by `around` from there: the results a mark
///   keeps and gives back (`mark_log`, `back`);
/// - the lambda a `CountStood` holds: the captures of a reading taken
///   back (`captures_kept`), and `walk.lambda()` again where a walk taken
///   up later stands as it stood (`count_resumes`).
///
/// A lambda begun in the walk and ended in it is innermost no more after
/// the walk: `lambda_ends` makes the one around it innermost, and by
/// `around` the readers reach only lambdas begun before it. A mark taken
/// in the walk is given back or kept in it, and one taken before it
/// truncates what the walk began. So after the walk such a lambda is
/// reached only through a `CountStood` made while it was open, by a part
/// walked later (`count_stood`) or an entry made under it
/// (`entry_made_here`), and both note it (`lambda_waited`).
///
/// A type read again in place of a walk begins none of the lambdas the
/// walk would have: nothing would have read them after it, and the
/// lambdas begun later are numbered one less each, a number being only
/// a place in `lambdas`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum WalkLeft {
    /// Nothing: a lambda begun and closed in the walk, with no capture
    /// and no walk taken up later standing in it, is read by no one
    /// after.
    Nothing,
    /// An event, a capture, or a lambda a walk taken up later stands in,
    /// which may capture through it then.
    Read,
}

#[cfg(test)]
mod tests {
    use super::WalkLeft;
    use crate::log::{CountKept, LogReadsForRules as _};
    use crate::value::LocalsMade;
    use luminus_terms::{Kind, Kinded, TermBuilder};

    /// A walk in an erased position that begins a lambda, does `inside`
    /// there and ends it: what it left.
    fn lambda_walked(inside: impl FnOnce(&mut CountKept)) -> WalkLeft {
        let mut count = CountKept::new();
        count.enter_erased();
        let before = count.logged_so_far();
        count.lambda_begins(LocalsMade::NONE, Kinded::Is(Kind::Runs));
        inside(&mut count);
        count.lambda_ends();
        count.logged_since(before)
    }

    #[test]
    fn a_lambda_begun_and_ended_leaves_nothing() {
        assert_eq!(lambda_walked(|_| {}), WalkLeft::Nothing);
    }

    #[test]
    fn a_part_walked_later_in_a_lambda_is_read() {
        assert_eq!(
            lambda_walked(|count| {
                count.count_stood();
            }),
            WalkLeft::Read
        );
    }

    #[test]
    fn an_entry_made_in_a_lambda_is_read() {
        let mut builder = TermBuilder::new();
        let (unknown, _) = builder.unknown();
        assert_eq!(
            lambda_walked(|count| count.entry_made_here(unknown)),
            WalkLeft::Read
        );
    }

    #[test]
    fn a_lambda_begun_before_the_walk_is_not_its_own() {
        let mut count = CountKept::new();
        count.enter_erased();
        count.lambda_begins(LocalsMade::NONE, Kinded::Is(Kind::Runs));
        count.count_stood();
        let before = count.logged_so_far();
        count.lambda_begins(LocalsMade::NONE, Kinded::Is(Kind::Runs));
        count.lambda_ends();
        assert_eq!(count.logged_since(before), WalkLeft::Nothing);
    }
}

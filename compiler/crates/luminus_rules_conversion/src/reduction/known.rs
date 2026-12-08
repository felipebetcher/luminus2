//! A field of a name whose value is a new value, read from what is known
//! of it (`language/syntax.md`, Unification: "a term over names in
//! scope").
//!
//! **The rule.** A statement reserved in front whose part runs a call
//! that is no term gives a new value: its name has no value, and the
//! unknown that stood for it is the name itself (`luminus_rules_writer`,
//! `settle_reserved`). The step's term, apart from the moves in front of
//! it, may still be a term over names in scope, all of it or some of its
//! fields: `(values = pass(pair.a.pointer), item = pair.a, read = m)`,
//! where `m` is a token the moves gave. The node of the name keeps what
//! is known of it beside it (`LocalNode::known`), as the cell of a call
//! keeps what its equation computed (`equation.rs`, `kept_value`): a
//! value of its type whose parts are those of the step's term that stand
//! in scope, and, where a part reads what the block bound, that
//! projection of the name itself, `name.0.read`. A projection of the
//! name, as weak head meets it (`spine.rs`, `compared_step`), is that
//! part where it is known and holds no part left to the name; any other
//! stays as it is, as a call with a field left to it computes only under
//! a projection of a field it does not leave (`equation.rs`,
//! `left_to_call`): opened, `name.0` would hold `name.0.read`, which a
//! reader that takes a value apart field by field reads through `name.0`
//! again. So
//! `name.0.values` converts with `pass(pair.a.pointer)`, and the type of
//! `name.0.read`, which reads it through the name, does too.
//!
//! **Why it is sound.** The equation the kept value states, `name.0 =
//! (values = pass(pair.a.pointer), ..)`, is the one the block of the
//! place gives by construction: its value is the tuple of the step's term
//! and what it leaves, and the term is evaluated once, where it was
//! typed, after the moves in front of it (`luminus_checker_tokens`,
//! `place_written`). The rules check each part where they make the kept
//! value, by writing it in the scope of the name (`quote`), and keep
//! only a part that stands there; conversion reads the kept value and
//! decides nothing of it. A kept part reads no name the block bound and
//! not the name itself, so a step never comes back to the neutral it
//! opened.
//!
//! **Why it is cheap.** A local that keeps nothing pays one bit of its
//! node, and the step on a spine whose head is no such name one look at
//! the head. The step on a projection of the name pays one lookup, the
//! node of the name, and one elimination for each projection it goes
//! down, and the walk of the tuples the kept value was built of at the
//! part reached. Its value is kept in the cell of the node it opened, so
//! the node met again is not opened again: it holds no part left to the
//! name, which evaluation would read through the cell back to itself.
//!
//! Time: O(the projections of the spine and the tuples of the part).
//! Space: the cell of the node.

use crate::layer::Converting;
use crate::reduction::spine::{Spine, Stepped};
use crate::value::{Neutral, Value};
use luminus_rules_block_in_work::run::Wrong;

impl<'s> Converting<'_, 's> {
    /// The step over a spine whose head is a name that keeps what is
    /// known of its fields (the top of the module): its projections from
    /// the head on, read in the kept value, down to the last, kept in the
    /// cell of the last; none where the part reached holds a part left to
    /// the name, which no step opens.
    pub(super) fn known_step(&mut self, spine: &Spine) -> Result<Option<Stepped>, Wrong> {
        Ok(self
            .known_reached(spine.nodes())?
            .map(|(at, value)| Stepped::computed(spine, at, value)))
    }

    /// A projection of a name that keeps what is known of its fields, read
    /// as a reader that steps what is written reads a binding
    /// (`read_through`): the part it is, where every elimination of the
    /// neutral is a projection and the part is known. None for any other
    /// neutral, after one look at its head. O(the projections).
    pub(crate) fn known_field(&mut self, neutral: Neutral) -> Result<Option<Value>, Wrong> {
        let Some(local) = self.machine.region()[neutral].head().local() else {
            return Ok(None);
        };
        if self.machine.region()[local].known().is_none() {
            return Ok(None);
        }
        let spine = self.spine(neutral);
        Ok(self
            .known_reached(spine.nodes())?
            .filter(|&(at, _)| at + 1 == spine.nodes().len())
            .map(|(_, value)| value))
    }

    /// The projections from the lowest of `nodes` on, read in what their
    /// head keeps: the last node read and its part, where the part holds
    /// no part left to the name.
    fn known_reached(&mut self, nodes: &[Neutral]) -> Result<Option<(usize, Value)>, Wrong> {
        let Some(&lowest) = nodes.first() else {
            return Ok(None);
        };
        let Some(local) = self.machine.region()[lowest].head().local() else {
            return Ok(None);
        };
        let Some(mut value) = self.machine.region()[local].known() else {
            return Ok(None);
        };
        let mut opened = None;
        for (at, &node) in nodes.iter().enumerate() {
            let Some(elimination) = self.machine.region()[node]
                .elimination()
                .filter(|elimination| elimination.projection().is_some())
            else {
                break;
            };
            value = self
                .machine
                .eliminate_value(self.writer, value, elimination)?;
            opened = Some(at);
        }
        let Some(at) = opened else {
            return Ok(None);
        };
        if self.holds_left(value, local)? {
            return Ok(None);
        }
        Ok(Some((at, value)))
    }

    /// Whether a part of what a name keeps holds a part left to the name:
    /// a projection of the name itself, which the kept value holds where
    /// the part is not known, at the part or in a tuple of it. A known
    /// part reads no name the block bound and not the name, so only the
    /// tuples of the part are walked. O(those tuples).
    // tidy(as_it_stands): what a name keeps is read as it was kept: a tuple, or a part that is a projection of the name or reads it not at all
    // tidy(ends): the tuples of a value, each field pushed once
    fn holds_left(&mut self, value: Value, local: crate::value::Local) -> Result<bool, Wrong> {
        let mut parts = vec![value];
        while let Some(part) = parts.pop() {
            let part = self.machine.force(self.writer, part)?.as_it_stands();
            if let Some(neutral) = part.neutral()
                && self.machine.region()[neutral].head().local() == Some(local)
            {
                return Ok(true);
            }
            if let Some(tuple) = part.tuple() {
                let fields = self.machine.region()[tuple].fields();
                for field in 0..fields.count() {
                    parts.extend(self.machine.region().argument(fields, field));
                }
            }
        }
        Ok(false)
    }
}

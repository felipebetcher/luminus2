//! A look (`language/tokens.md`, A look): tokens read and not taken.
//!
//! **The rule.** Two forms look at tokens. A call of a tracked function
//! whose type gives back every token it takes, at the type it took it,
//! and gives nothing else that is counted (`Check::looks`), is a look
//! where nothing runs: a term, which takes none of its tokens. The load
//! of the tag of a `match` on an address is a look where code runs
//! (`tags.rs`). Each token a look takes is a variable held in the
//! program, or a field at any depth of one held so (`looked_place`),
//! each once, and they were in hand together: a look that runs, where
//! it runs; one where nothing runs, at some point of its path before
//! it, which is where the last of them was bound. The replay of the
//! count checks it (`replay/uses.rs`, `looked`): the log holds one event
//! for each look (`Event::Look`), wherever it stands.
//!
//! **Why it is sound.** A tracked function is a ghost step, which the
//! model reads `tokens ⊢ |={E}=> tokens ∗ rest` (`model/README.md`, How
//! a row is read). One that gives its tokens back at their types leaves
//! them as they were, and the rest of what it gives is not counted, so
//! it is held `ghost` or `free`: copied, and carried by the frame. So the
//! step may be taken at any point where its tokens were in hand together
//! and what it gave kept to the look: a ghost update may stand before
//! any step of a program (Iris, `fupd_wp`), and a persistent proposition
//! is framed past every step after it. Where code runs, the load reads
//! the cell where it runs, so its token is in hand there. A fact is of
//! values, an address, a part, a content, so it stays true once its
//! tokens were held together, whatever happens to them after: an
//! address outlives its cell (`language/memory.md`, Addresses).
//!
//! **Elsewhere.** Iris states each fact as a lemma that keeps the
//! points-to (`pointsto_valid`, `pointsto_ne`), used inside a proof that
//! threads its resources; RustBelt reads `&` as a reborrow that gives
//! the owner back; Viper's heap-dependent functions and VeriFast's
//! lemmas that produce what they consume read a permission and leave
//! it. Here a hole is a term in an erased position, which threads
//! nothing, so the rules take the step at the last binding of its
//! tokens by a lookup in the count, not by threading them.
//!
//! Time: the binders and the result of the function type once, with one
//! comparison of types for each token given back, and the fields read
//! for each token's place. Space: the binders.

use crate::frames::FramesForRules;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::QuestionsForRules;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_terms::{Class, Kind};

use crate::layer::Counting;
use crate::value::{Elimination, Head, Holding, Local, Origin, Value};
use luminus_rules_block_in_work::run::Refusal;
use luminus_rules_block_in_work::run::Rule;
use luminus_rules_conversion::class::Held;
use luminus_rules_conversion::layer::{Aside, Gives};

/// A token's place: the variable, and the fields read of it, each with
/// its type and the mark of its binder, the first read first.
type Place = (Local, Vec<(u32, Value, Option<Class>)>);

impl Counting<'_, '_> {
    /// Whether a part of a tracked function, a binder or a part of its
    /// result, is counted: held as the field of a value held `tracked`.
    fn counted_in_tracked(&mut self, mark: Option<Class>, type_: Value) -> Rule<bool> {
        match self.converting().held(mark, type_, Held::Tracked) {
            Ok(held) => Ok(held.once()),
            Err(Refusal::Stuck(_)) => Ok(false),
            Err(other) => Err(other),
        }
    }

    /// Whether a token is one a look may take: a variable bound where
    /// uses are counted and held so, or a field of one held so, that holds
    /// no mark of a cell in the frame. The replay
    /// of the count judges it again where the look stands
    /// (`replay/uses.rs`, `looked`); a proposer asks it before it writes
    /// a look. O(the fields).
    ///
    /// # Errors
    ///
    /// What reading the class of a type refuses.
    pub fn looked_in_hand(&mut self, token: Value) -> Rule<bool> {
        let Some((local, parts)) = self.looked_place(token)? else {
            return Ok(false);
        };
        let node = self.machine.region()[local];
        let (Origin::Bound(Holding::Held { mark, tracked })
        | Origin::Field {
            holding: Holding::Held { mark, tracked },
            ..
        }) = node.origin()
        else {
            return Ok(false);
        };
        let inside = if tracked { Held::Tracked } else { Held::Linear };
        let mut held = self.converting().held(mark, node.type_(), inside)?;
        let mut type_ = node.type_();
        for (_, part, mark) in parts {
            held = self.converting().held(mark, part, held)?;
            type_ = part;
        }
        // A value that holds the mark of a cell in the frame is taken only
        // where the cell ends (`Check::take`), so no look is given it.
        Ok(held.once() && !self.holds_frame(type_)?)
    }

    /// The place of a token a look takes: a variable, or a field at any
    /// depth of one. None for any other value. O(the fields).
    pub(crate) fn looked_place(&mut self, value: Value) -> Rule<Option<Place>> {
        let mut read = Vec::new();
        let mut at = self.machine.force(self.writer, value)?;
        let local = loop {
            match at.blocking() {
                luminus_values::value::Blocking::OnAVariable(
                    luminus_values::value::StuckOn::Local(local),
                ) => break local,
                luminus_values::value::Blocking::OnAVariable(
                    luminus_values::value::StuckOn::Neutral(neutral),
                ) => {
                    let node = self.machine.region()[neutral];
                    let Some(field) = node.elimination().and_then(Elimination::projection) else {
                        return Ok(None);
                    };
                    read.push((at, field));
                    at = match (node.of(), node.head()) {
                        (Some(of), _) => Value::neutral(of),
                        (None, Head::Local(local)) => Value::local(local),
                        _ => return Ok(None),
                    };
                }
                luminus_values::value::Blocking::Whole
                | luminus_values::value::Blocking::OnAnUnknown
                | luminus_values::value::Blocking::Suspended => return Ok(None),
            }
        };
        read.reverse();
        let mut whole = Value::local(local);
        let mut whole_type = self.machine.region()[local].type_();
        let mut parts = Vec::with_capacity(read.len());
        for (value, field) in read {
            let (mark, type_) = self.field_type(whole_type, whole, field)?;
            parts.push((field, type_, mark));
            whole = value;
            whole_type = type_;
        }
        Ok(Some((local, parts)))
    }
}

/// What of this module the layers of the rules above the count run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export it.
/// Each method is written once, in the `impl` below.
pub trait LooksForRules<'s> {
    /// The positions of the binders at which a call of a function type
    /// on `arguments` takes its tokens, where it is a look: tracked, and
    /// each part of its result that is counted is of the type of one
    /// binder that is counted, each binder given back once. None for any
    /// other. The binders are read at the arguments, so that a binder of
    /// a type that a parameter makes counted or not is read as the call
    /// makes it.
    fn looks(&mut self, function_type: Value, arguments: &[Value]) -> Rule<Option<Vec<usize>>>;
}

impl<'s> LooksForRules<'s> for Counting<'_, 's> {
    fn looks(&mut self, function_type: Value, arguments: &[Value]) -> Rule<Option<Vec<usize>>> {
        let mut telescope = self.converting().telescope(function_type)?;
        if self.converting().telescope_kind(&telescope)? != Kind::Tracked
            || arguments.len() != (telescope.count() - telescope.given()) as usize
        {
            return Ok(None);
        }
        let mut taken: Vec<(usize, Value)> = Vec::new();
        for (position, &argument) in arguments.iter().enumerate() {
            let mark = self.converting().next_binder(&telescope)?.mark;
            let type_ = self.converting().parameter(&telescope)?;
            if self.counted_in_tracked(mark, type_)? {
                taken.push((position, type_));
            }
            self.converting().give(&mut telescope, argument)?;
        }
        let positions: Vec<usize> = taken.iter().map(|&(position, _)| position).collect();
        let result = self.converting().result(&telescope)?;
        let mut given = Vec::new();
        match self.converting().settled_head(result)?.tuple_type() {
            Some(closure) => {
                let mut fields = self.converting().telescope_of(closure)?;
                self.over_binders(&mut fields, |check, fields, type_| {
                    let mark = check.converting().next_binder(fields)?.mark;
                    if check.counted_in_tracked(mark, type_)? {
                        given.push(type_);
                    }
                    Ok::<_, Refusal>(Gives::<()>::Variable)
                })?;
            }
            None => {
                if self.counted_in_tracked(None, result)? {
                    given.push(result);
                }
            }
        }
        if given.len() != taken.len() {
            return Ok(None);
        }
        for type_ in given {
            let mut back = None;
            for (at, &(_, binder)) in taken.iter().enumerate() {
                if self.converting().converts_as_it_stands(binder, type_)? {
                    back = Some(at);
                    break;
                }
            }
            let Some(at) = back else {
                return Ok(None);
            };
            taken.swap_remove(at);
        }
        Ok(Some(positions))
    }
}

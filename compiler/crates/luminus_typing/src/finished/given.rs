//! The check of a term given whole: the driver of a finished term reading
//! a term written back, which the entries ask of it (`entries.rs`,
//! `ReadsBack`), and an operand read where its part stands.
//!
//! Time: O(the term), as the walk of the driver (`walk.rs`).

use crate::finished::walk::WalkForRules;
use crate::kernel::typed::TypedPartsForRules;
use luminus_count::layer::HoldsCountKept;
use luminus_terms::{Read as _, Term};
use luminus_work::run::Refusal;

use crate::kernel::entries::{ReadAs, ReadsBack};
use crate::kernel::layer::Typing;
use crate::kernel::typed::Typed;
use crate::value::{Environment, Value};

impl ReadsBack for Typing<'_, '_> {
    fn read_at(
        &mut self,
        term: Term,
        environment: Environment,
        read: ReadAs,
        written_back: bool,
    ) -> Result<Typed, Refusal> {
        let around = std::mem::replace(&mut self.kept.reading_back, written_back);
        self.count_kept_mut().enter_erased();
        self.count_kept_mut().reading_back(true);
        let typed = match read {
            ReadAs::Checked(expected) => self.check_term(term, environment, expected),
            ReadAs::Inferred => self.infer_written(term, environment),
            ReadAs::Operand(expected) => self.operand_read(term, environment, Some(expected)),
            ReadAs::Signature(signature) => self.infer_signature(term, environment, signature),
        };
        if let Ok(typed) = &typed {
            self.stands_inside(typed);
        }
        self.count_kept_mut().reading_back(false);
        self.count_kept_mut().leave();
        self.kept.reading_back = around;
        typed
    }
}

impl Typing<'_, '_> {}

/// What of this module the layers of the rules above the count run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export it.
/// Each method is written once, in the `impl` below.
pub trait GivenForRules<'s> {
    /// Reads a value written back as an operand where the part stands:
    /// inferred where its class is that of a term whose type the rules
    /// find, and checked against the type expected otherwise: what its
    /// comparisons leave blocked is handed back, as `read_at` says.
    fn operand_read(
        &mut self,
        term: Term,
        environment: Environment,
        expected: Option<Value>,
    ) -> Result<Typed, Refusal>;
}

impl<'s> GivenForRules<'s> for Typing<'_, 's> {
    // tidy(decides inferable): how a term written back as an operand is read, inferred or checked,
    // which writes nothing
    fn operand_read(
        &mut self,
        term: Term,
        environment: Environment,
        expected: Option<Value>,
    ) -> Result<Typed, Refusal> {
        let around = std::mem::replace(&mut self.kept.reading_back, true);
        let typed = match (self.writer.inferable(term), expected) {
            (Ok(inferable), _) => self.infer(inferable, environment).map(Typed::from),
            (Err(term), Some(expected)) => self.check_term(term, environment, expected),
            (Err(term), None) => self.infer_written(term, environment),
        };
        self.kept.reading_back = around;
        typed
    }
}

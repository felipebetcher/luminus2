//! The rules of a form that answer at once: a sort, a mention, a variable
//! and a projection.
//!
//! The type of a sort is a sort one level up (`level.rs`). A projection
//! walks the telescope of its record up to its field, O(the fields before
//! it), as Lean's `infer_proj` does.
//!
//! Time: O(1) for each rule beside the conversion it asks and the
//! telescope a projection walks.

use crate::kernel::layer::Typing;
use crate::kernel::typed::Typed;
use crate::kernel::typed::TypedPartsForRules;
use crate::kernel::types::TypesForRules;
use luminus_conversion::layer::HoldsConverting;
use luminus_conversion::rules_only::LevelForRules;
use luminus_conversion::rules_only::SitesForRules;
use luminus_count::layer::{HoldsCountKept, HoldsCounting};
use luminus_count::log::{Subject, SubjectKind};
use luminus_count::rules_only::FramesForRules;
use luminus_count::rules_only::LogForRules;
use luminus_count::rules_only::SubjectForRules;
use luminus_terms::{Class, Form, Inferable, Read, Target};
use luminus_work::builder::Fresh;
use luminus_work::run::Rule;
use luminus_work::run::Wrong;

impl<'s> Typing<'_, 's> {
    /// The rule of a sort: a type of the class it states, one level
    /// above its own (`level.rs`). A sort written has a site of its own,
    /// but one at the lowest level (`lowest`), which names no level.
    ///
    /// # Errors
    ///
    /// `Malformed` where the node read is no sort.
    pub fn sort(&mut self, node: Fresh, class: Option<Class>, lowest: bool) -> Rule<Typed> {
        let site = match Typing::<'_, 's>::existing(node) {
            Some((term, _)) => match self.writer.form(term) {
                Form::Sort(_, site) => site,
                Form::Variable(_)
                | Form::Mention(..)
                | Form::FunctionType { .. }
                | Form::Function { .. }
                | Form::Application { .. }
                | Form::Sequence { .. }
                | Form::Match(..)
                | Form::TupleType { .. }
                | Form::Tuple { .. }
                | Form::Projection { .. }
                | Form::Primitive { .. }
                | Form::Cast { .. }
                | Form::Decided { .. }
                | Form::Ap { .. }
                | Form::Number { .. }
                | Form::Offset { .. }
                | Form::List { .. }
                | Form::Unknown { .. } => return Err(Wrong::malformed().into()),
            },
            None if lowest => None,
            None => Some(self.converting().new_site()?),
        };
        let type_ = self.converting().type_of_sort(site)?;
        Ok(self.typed(node, type_, None, |builder| {
            builder.sort(class, site).term()
        }))
    }

    /// The rule of a mention of a member: of the type it is declared at,
    /// read at a site of its own where its block has levels, and none
    /// where it is of the block in work or of a block with none.
    ///
    /// # Errors
    ///
    /// `Undeclared` where the member has no type yet.
    pub fn mention(&mut self, node: Fresh, target: Target) -> Rule<Typed> {
        let site = match Typing::<'_, 's>::existing(node) {
            Some((term, _)) => match self.writer.form(term) {
                Form::Mention(_, site) => site,
                Form::Variable(_)
                | Form::Sort(..)
                | Form::FunctionType { .. }
                | Form::Function { .. }
                | Form::Application { .. }
                | Form::Sequence { .. }
                | Form::Match(..)
                | Form::TupleType { .. }
                | Form::Tuple { .. }
                | Form::Projection { .. }
                | Form::Primitive { .. }
                | Form::Cast { .. }
                | Form::Decided { .. }
                | Form::Ap { .. }
                | Form::Number { .. }
                | Form::Offset { .. }
                | Form::List { .. }
                | Form::Unknown { .. } => return Err(Wrong::malformed().into()),
            },
            None => match target {
                Target::Own(_) => None,
                Target::Imported(import) => {
                    let (block, _) = luminus_terms::Imports::imported(self.writer, import);
                    match block.has_levels() {
                        true => Some(self.converting().new_site()?),
                        false => None,
                    }
                }
            },
        };
        let type_ = self.mention_type(target, site)?;
        // What may not end the member holds stands where the mention is
        // taken (`holds.rs`).
        let root = self.machine.root();
        let global = self.machine.resolve(self.writer, root, target);
        let function = self
            .converting()
            .settled_head(type_)?
            .function_type()
            .is_some();
        let holding = self.mention_holds(target, global, function);
        let typed = self.typed(node, type_, holding, |builder| {
            builder.mention(target, site).term()
        });
        Ok(typed)
    }

    /// The rule of a projection: the type of the value is a record with
    /// that field, and the projection has the type of the field under the
    /// fields before it, each the projection of the value. The answer is
    /// that type and the field as a value. The value is what the driver
    /// walked as `subject`: where it is a local, the use is of that field
    /// of it alone. O(the fields before it).
    ///
    /// # Errors
    ///
    /// `NotARecord`, `FieldCount`, and the unknown the type waits on.
    pub fn projection(
        &mut self,
        node: Fresh,
        value: Typed<Inferable>,
        subject: &Subject,
        field: u32,
    ) -> Rule<Typed> {
        let holding = self.take_passing(&value)?;
        let value_type = value.type_();
        let whole = self.value(&value)?;
        let (mark, type_) = self.counting().field_type(value_type, whole, field)?;
        // A field of a proof is read only where it is a proposition.
        if self.converting().is_proposition(value_type)?
            && !self.converting().is_proposition(type_)?
        {
            return Err(Wrong::Fault(luminus_work::run::FaultKind::DataOutOfProof).into());
        }
        self.counting().names_its_value(subject)?;
        // A capture is a path: what a lambda took of a local by a path
        // written is the field read of it. A path is a variable or a
        // projection of one, by its term: a value that only comes to a
        // path, `{ q = pair; q }`, took the local whole.
        if self.written_path(value.term().term()) {
            self.count_kept_mut()
                .capture_narrowed(subject.raised(), field);
        }
        self.count_kept_mut().take_subject(
            subject,
            SubjectKind::Project {
                whole: value_type,
                field,
                type_,
                mark,
            },
        );
        let part = self.here(&value);
        let holding = self.field_holds(holding, field)?;
        let typed = self.typed(node, type_, holding, |builder| {
            builder.projection(part, field).term()
        });
        Ok(typed)
    }

    /// Whether a term is a path written: a variable, or a projection of
    /// a path. O(the projections).
    fn written_path(&self, mut term: luminus_terms::Term) -> bool {
        loop {
            match self.writer.form(term) {
                Form::Variable(_) => return true,
                Form::Projection { value, .. } => term = value.term(),
                Form::Mention(..)
                | Form::Sort(..)
                | Form::FunctionType { .. }
                | Form::Function { .. }
                | Form::Application { .. }
                | Form::Sequence { .. }
                | Form::Match(..)
                | Form::TupleType { .. }
                | Form::Tuple { .. }
                | Form::Primitive { .. }
                | Form::Cast { .. }
                | Form::Decided { .. }
                | Form::Ap { .. }
                | Form::Number { .. }
                | Form::Offset { .. }
                | Form::List { .. }
                | Form::Unknown { .. } => return false,
            }
        }
    }

    /// The rule of a variable: a local in scope, of the type of its
    /// binder, used where it stands. A run that writes writes the
    /// variable of the binder of the local, at the level it keeps
    /// (`Check::local_level`).
    ///
    /// # Errors
    ///
    /// `Malformed` where a run that writes has the local out of scope.
    pub fn variable(&mut self, node: Fresh, local: crate::value::Local) -> Rule<Typed> {
        let level = match Typing::<'_, 's>::existing(node) {
            Some(_) => None,
            None => Some(self.local_level(local, None).ok_or(Wrong::malformed())?),
        };
        let type_ = self.counting().mention_local(local);
        let environment = self.writer.environment(node);
        self.counting().captured(local, environment);
        let holding = self.kept.local_holding(local);
        let typed = self.typed(node, type_, holding, |builder| {
            builder
                .at(level.expect("a node to write has the level of its local"))
                .term()
        });
        Ok(match self.counting().holds_frame(type_)? {
            true => typed.holding_a_mark(),
            false => typed,
        })
    }
}

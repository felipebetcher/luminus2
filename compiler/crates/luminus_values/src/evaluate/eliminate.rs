//! Eliminations: a member as a mention reads it, a function at its
//! arguments, the field of a value, and the constructor a value is of.
//!
//! A member mentioned under one reading is one value, wherever it is
//! mentioned: a definition one neutral, so its body is opened once and
//! its value held once (Rocq keeps one value for each constant of a
//! conversion, `kernel/cClosure.ml`, `Table`), and a member that never
//! unfolds one rigid, so an answer kept of it serves every mention
//! (`member`).
//!
//! Time: O(1) for each elimination, beside the run of the machine a
//! function's body asks; a constructor at its arguments, O(the
//! arguments).
//!
//! tidy(tests_variant ValueForm): the crate of values, whose machine reads each kind of value it
//! computes

use crate::evaluate::machine::Control;
use crate::evaluate::state::State;
use crate::limits::{Shortcut, Wrong};
use crate::nodes::ConstructorShape;
use crate::value::ValueForm;
use crate::value::{
    Arguments, ClosureNode, Elimination, Environment, Global, Head, Instance, Mention, Rigid,
    RigidNode, Value,
};
use luminus_terms::TermBuilder;
use luminus_terms::{ConstructorNumber, Declaration, Form, Known, Site, Target};

impl<'s> State<'s> {
    #[inline]
    pub fn mention(
        &mut self,
        work: &TermBuilder<'s>,
        at: Instance,
        target: Target,
        site: Option<Site>,
    ) -> Result<Value, Wrong> {
        let mention = self.mention_of(work, at, target, site)?;
        self.member(work, mention)
    }

    /// The one value of a member as a mention reads it, wherever the
    /// mention is written or a rule mentions it: a neutral for a
    /// definition, whose body is then opened once and held once, and a
    /// rigid for any other member, which every answer kept of it serves.
    /// O(1) expected.
    pub fn member(&mut self, work: &TermBuilder<'s>, mention: Mention) -> Result<Value, Wrong> {
        // Whether it unfolds is read at each mention: a member of the
        // block in work declared ahead is a definition, or no member
        // that unfolds, only from where it is written.
        let unfolds = match self
            .declaration(work, mention.global())
            .ok_or(Wrong::Undeclared)?
            .giving()
        {
            luminus_terms::Giving::Body => true,
            luminus_terms::Giving::External
            | luminus_terms::Giving::StaticCell
            | luminus_terms::Giving::Data => false,
        };
        if !unfolds {
            let key = mention.key();
            let shared = self.takes(Shortcut::Mentions);
            if shared
                && let Some(value) = self.region.nodes.mentioned(key)
                && value.as_it_stands().application(&self.region).is_some()
            {
                return Ok(value);
            }
            let value = self.member_at(work, RigidNode::new(mention, None))?;
            if shared {
                // Over a neutral kept before the member was written.
                self.region.nodes.mention(key, value);
            }
            return Ok(value);
        }
        let key = mention.key();
        let shared = self.takes(Shortcut::Mentions);
        if shared
            && let Some(value) = self.region.nodes.mentioned(key)
            && value.as_it_stands().neutral().is_some()
        {
            return Ok(value);
        }
        let value = self
            .region
            .nodes
            .neutral(Head::Definition(mention), None, None);
        if shared {
            // Over a rigid kept before the member was written.
            self.region.nodes.mention(key, value);
        }
        Ok(value)
    }

    /// The value of a member at its arguments, or alone: a constructor at
    /// a run of its arguments, or one of no binder alone, is that
    /// constructor applied (`ConstructedNode`), its parameters apart from
    /// its fields; any other member, and a constructor that takes binders
    /// alone, as a function is, is a member applied (`RigidNode`). Every
    /// value a member heads is made here or by `constructed`, so no
    /// constructor applied is a rigid value. O(1).
    ///
    /// # Errors
    ///
    /// `Malformed` for a constructor whose declaration cannot be read, and
    /// for one at a run that is not its parameters and its fields.
    pub fn member_at(&mut self, work: &TermBuilder<'s>, member: RigidNode) -> Result<Value, Wrong> {
        let Some(shape) = self.constructor_shape(work, member.mention)? else {
            return Ok(self.region.nodes.rigid(member));
        };
        let arguments = match member.arguments {
            Some(arguments) => arguments,
            // A constructor that takes binders is a function alone.
            None if shape.parameters > 0 || shape.fields > 0 => {
                return Ok(self.region.nodes.rigid(member));
            }
            None => Arguments::NONE,
        };
        let node = crate::value::ConstructedNode::new(member.mention, shape, arguments);
        Ok(self
            .region
            .nodes
            .constructed(node.ok_or(Wrong::malformed())?))
    }

    /// What the declaration of a member says its applications hold, where
    /// it is a constructor; none for any other member. Its type is read as
    /// written, since the machine opens nothing here: a function type of
    /// every binder, or its former, alone or at its indices, for one of no
    /// binder. The rule of a constructor refuses one this does not read
    /// (`luminus_rules_typing`, `declarations.rs`, `constructor`). O(1).
    ///
    /// # Errors
    ///
    /// `Malformed` where its former is no `type`, its type has fewer
    /// binders than its former has parameters, or its type is written
    /// otherwise, as through a definition.
    pub fn constructor_shape(
        &mut self,
        work: &TermBuilder<'s>,
        mention: Mention,
    ) -> Result<Option<ConstructorShape>, Wrong> {
        let global = mention.global();
        let Some((type_, _, number, _)) = self
            .declaration(work, global)
            .and_then(Declaration::constructor)
        else {
            return Ok(None);
        };
        let former = self.former_of(work, global).ok_or(Wrong::malformed())?;
        let parameters = self.parameters(work, former)?;
        let reading = mention.reading();
        // The binders, and the member a type of no binder is headed by.
        let (binders, head) = match self.form(work, reading, type_) {
            Form::FunctionType { binders, .. } => (binders.len(), None),
            Form::Mention(target, _) => (0, Some(target)),
            Form::Application { function, .. } => {
                match self.form(work, reading, function.term()).mention() {
                    Some((target, _)) => (0, Some(target)),
                    None => return Err(Wrong::malformed()),
                }
            }
            Form::Variable(_)
            | Form::Sort(..)
            | Form::Function { .. }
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
            | Form::Unknown { .. } => return Err(Wrong::malformed()),
        };
        if let Some(target) = head {
            let named = self.resolve(work, reading, target);
            if !self.same_global(named, former) {
                return Err(Wrong::malformed());
            }
        }
        let fields = u32::try_from(binders)
            .ok()
            .and_then(|binders| binders.checked_sub(parameters))
            .ok_or(Wrong::malformed())?;
        Ok(Some(ConstructorShape {
            number,
            parameters,
            fields,
        }))
    }

    /// The one value of a member that never unfolds as a mention reads
    /// it, a former, a constructor or a member with no body, for a rule
    /// that knows the member is one (`member`). O(1) expected.
    pub fn rigid_member(&mut self, mention: Mention) -> Rigid {
        let key = mention.key();
        let shared = self.takes(Shortcut::Mentions);
        if shared
            && let Some(ValueForm::Rigid(rigid)) =
                self.region.nodes.mentioned(key).map(Value::as_it_stands)
        {
            return rigid;
        }
        let rigid = self.region.nodes.rigid_node(RigidNode {
            mention,
            arguments: None,
        });
        if shared {
            // Over a neutral kept before the member was written.
            self.region.nodes.mention(key, Value::rigid(rigid));
        }
        rigid
    }

    /// The neutral that eliminates a value whose head does not reduce.
    pub fn eliminated(&mut self, value: Value, elimination: Elimination) -> Result<Value, Wrong> {
        let (head, of) = match value.as_it_stands() {
            ValueForm::Local(local) => (Head::Local(local), None),
            ValueForm::Unknown(flexible) => (Head::Unknown(flexible), None),
            ValueForm::Neutral(neutral) => (self.region[neutral].head, Some(neutral)),
            // What a member with no body gives: the caller saw that it
            // is no constructor and no former.
            ValueForm::Rigid(rigid) => (Head::Member(rigid), None),
            ValueForm::Constructed(_)
            | ValueForm::Sort(..)
            | ValueForm::FunctionType(_)
            | ValueForm::Function(_)
            | ValueForm::TupleType(_)
            | ValueForm::Tuple(_)
            | ValueForm::Suspended(_)
            | ValueForm::Over(_)
            | ValueForm::Literal(_) => return Err(Wrong::malformed()),
        };
        Ok(self.region.nodes.neutral(head, of, Some(elimination)))
    }

    /// A function, forced, at its arguments.
    pub(super) fn apply(
        &mut self,
        work: &TermBuilder<'s>,
        function: Value,
        arguments: Arguments,
    ) -> Result<Control, Wrong> {
        match function.as_it_stands() {
            ValueForm::Function(closure) => {
                let closure = self.region[closure];
                let (_, count, Some(body)) = self.shape(work, closure)? else {
                    return Err(Wrong::malformed());
                };
                if count != arguments.count as usize {
                    return Err(Wrong::malformed());
                }
                let frame = self.region.nodes.frame_over(closure.environment, arguments);
                Ok(Control::Enter(ClosureNode {
                    instance: closure.instance,
                    term: body,
                    environment: Environment::of(closure.environment, frame, arguments.count),
                }))
            }
            ValueForm::Rigid(rigid) => {
                let node = self.region[rigid];
                if node.arguments.is_some() {
                    // What a declared function gave is called.
                    if !self.has_no_body(work, node.global()) {
                        return Err(Wrong::malformed());
                    }
                    let called = Elimination::Apply(arguments);
                    return Ok(Control::Return(self.eliminated(function, called)?));
                }
                // The number of an integer of a fixed type, and the bits
                // of a float, compute on a literal, so the call is a
                // neutral that may open.
                if matches!(
                    self.known(work, node.global()),
                    Some(Known::NumberOf { .. })
                ) {
                    let called = Elimination::Apply(arguments);
                    return Ok(Control::Return(self.eliminated(function, called)?));
                }
                Ok(Control::Return(self.member_at(
                    work,
                    RigidNode {
                        arguments: Some(arguments),
                        ..node
                    },
                )?))
            }
            stuck @ (ValueForm::Sort(..)
            | ValueForm::FunctionType(_)
            | ValueForm::TupleType(_)
            | ValueForm::Tuple(_)
            | ValueForm::Constructed(_)
            | ValueForm::Local(_)
            | ValueForm::Unknown(_)
            | ValueForm::Neutral(_)
            | ValueForm::Suspended(_)
            | ValueForm::Over(_)
            | ValueForm::Literal(_)) => Ok(Control::Return(
                self.eliminated(Value::from(stuck), Elimination::Apply(arguments))?,
            )),
        }
    }

    /// What a function comes to at its arguments.
    #[inline]
    pub fn applied(
        &mut self,
        work: &TermBuilder<'s>,
        function: Value,
        arguments: Arguments,
    ) -> Result<Value, Wrong> {
        self.eliminate_value(work, function, Elimination::Apply(arguments))
    }

    /// How many parameters a former has, as it states. O(1).
    #[inline]
    pub fn parameters(&self, work: &TermBuilder<'s>, former: Global) -> Result<u32, Wrong> {
        match self.declaration(work, former) {
            Some(Declaration::Former { parameters, .. }) => Ok(parameters),
            _ => Err(Wrong::malformed()),
        }
    }

    /// The field of that number of a value: the field itself where the
    /// value is a tuple or a constructor with its arguments, in O(1), and
    /// otherwise the neutral that waits on the value.
    #[inline]
    pub fn project(
        &mut self,
        work: &TermBuilder<'s>,
        value: Value,
        field: u32,
    ) -> Result<Value, Wrong> {
        let value = self.force(work, value)?;
        self.field(work, value, field)
    }

    /// The field of that number of a value that is forced.
    pub(super) fn field(
        &mut self,
        work: &TermBuilder<'s>,
        value: Value,
        field: u32,
    ) -> Result<Value, Wrong> {
        let fields = match value.as_it_stands() {
            ValueForm::Tuple(tuple) => self.region[tuple].fields,
            ValueForm::Constructed(constructed) => self.region[constructed].fields(),
            // A field of what a declared function gives waits.
            ValueForm::Rigid(handle) => {
                if !self.has_no_body(work, self.region[handle].global()) {
                    return Err(Wrong::malformed());
                }
                return self.eliminated(value, Elimination::Project(field));
            }
            stuck @ (ValueForm::Sort(..)
            | ValueForm::FunctionType(_)
            | ValueForm::Function(_)
            | ValueForm::TupleType(_)
            | ValueForm::Local(_)
            | ValueForm::Unknown(_)
            | ValueForm::Neutral(_)
            | ValueForm::Suspended(_)
            | ValueForm::Over(_)
            | ValueForm::Literal(_)) => {
                return self.eliminated(Value::from(stuck), Elimination::Project(field));
            }
        };
        self.region
            .argument(fields, field)
            .ok_or(Wrong::malformed())
    }

    /// The evidence that a value is stuck on a member that failed, as
    /// rustc's `references_error` reads a flag of a type: a call of one,
    /// or a neutral whose head is one, which every level of a spine
    /// holds, read through what a suspension computed already and with
    /// nothing computed; noted in the readings, so a difference a reading
    /// that holds this one makes rests on it too (`Region::failed_since`).
    /// None for any other value. O(1) beside the suspensions on the way.
    pub fn stuck_on_failure(
        &mut self,
        work: &TermBuilder<'s>,
        mut value: Value,
    ) -> Option<luminus_terms::Failed> {
        while let ValueForm::Suspended(suspended) = value.as_it_stands() {
            value = self.region[suspended].forced?;
        }
        let rigid = if let ValueForm::Rigid(rigid) = value.as_it_stands() {
            rigid
        } else if let ValueForm::Neutral(neutral) = value.as_it_stands()
            && let Some(rigid) = self.region[neutral].head().member()
        {
            rigid
        } else {
            return None;
        };
        let global = self.region[rigid].global();
        let failed = self.declaration(work, global)?.failed()?;
        self.region.readings.met_failure(failed);
        Some(failed)
    }

    /// Whether a member is declared with no body: a declared function or
    /// value, which nothing opens, and no constructor and no former.
    #[inline]
    pub fn has_no_body(&mut self, work: &TermBuilder<'s>, global: Global) -> bool {
        match self.declaration(work, global) {
            Some(Declaration::External { .. } | Declaration::Declared { .. }) => true,
            Some(
                Declaration::Definition { .. }
                | Declaration::StaticCell { .. }
                | Declaration::Former { .. }
                | Declaration::Constructor { .. },
            )
            | None => false,
        }
    }

    /// Which constructor a forced value is of, for whoever takes it
    /// apart, a `match`, a statement and whoever writes one back: its
    /// number and its fields. A number and
    /// a list are the constructor they stand for (`constructor_parts`).
    /// None where the value waits, as what a declared member gives does.
    /// O(1), and for a literal the values of its fields.
    ///
    /// # Errors
    ///
    /// `Malformed` for a member that is neither, as a former.
    pub fn taken(
        &mut self,
        work: &TermBuilder<'s>,
        value: Value,
    ) -> Result<Option<(ConstructorNumber, Arguments)>, Wrong> {
        let rigid = match value.as_it_stands() {
            ValueForm::Rigid(handle) => self.region[handle],
            ValueForm::Constructed(constructed) => {
                let node = self.region[constructed];
                return Ok(Some((node.number(), node.fields())));
            }
            ValueForm::Literal(_) => return self.constructor_parts(value),
            ValueForm::Sort(..)
            | ValueForm::FunctionType(_)
            | ValueForm::Function(_)
            | ValueForm::TupleType(_)
            | ValueForm::Tuple(_)
            | ValueForm::Local(_)
            | ValueForm::Unknown(_)
            | ValueForm::Neutral(_)
            | ValueForm::Suspended(_)
            | ValueForm::Over(_) => return Ok(None),
        };
        // What a member with no body gives waits.
        if self.has_no_body(work, rigid.global()) {
            Ok(None)
        } else {
            Err(Wrong::malformed())
        }
    }

    /// The value of a constructor of the `type` a former is, at the
    /// parameters it is given and at values for the fields: what a case
    /// takes apart where it is of that constructor. O(the arguments).
    ///
    /// # Errors
    ///
    /// `Malformed` where the former is given fewer arguments than it has
    /// parameters.
    pub fn of_constructor(
        &mut self,
        work: &TermBuilder<'s>,
        former: RigidNode,
        constructor: Mention,
        fields: &[Value],
    ) -> Result<Value, Wrong> {
        let parameters = self.parameters(work, former.global())?;
        let given = former.given();
        let of_type = given.first(parameters).ok_or(Wrong::malformed())?;
        let mut values = Vec::with_capacity(parameters as usize + fields.len());
        for value in self.region.arguments(of_type) {
            values.push(value.ok_or(Wrong::malformed())?);
        }
        values.extend_from_slice(fields);
        let arguments = self.run_of(&values);
        self.member_at(work, RigidNode::new(constructor, Some(arguments)))
    }

    /// The value of a constructor a value is written with, with its
    /// number: a value of a constructor, and a number or a list as the
    /// constructor it stands for (`constructor_form`). None for any
    /// other value, a type among them. The value is given at the head
    /// its reader needs. O(1), and one value for a literal.
    pub fn constructor_of(
        &mut self,
        work: &TermBuilder<'s>,
        value: Value,
    ) -> Result<Option<crate::value::ConstructedNode>, Wrong> {
        let formed = self.constructor_form(work, value)?;
        Ok(formed.as_it_stands().constructor_applied(&self.region))
    }
}

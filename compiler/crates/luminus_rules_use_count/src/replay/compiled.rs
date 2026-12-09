//! What is compiled, as the replay finds it (`language/compilation.md`,
//! Layout and Instances; `copies.rs`).
//!
//! **A layout.** Each binder that runs, held `linear` or `free` where code
//! runs, has a layout: a parameter, a local, a field, a binder of a join
//! point, and the result of a function that runs, which a value of the
//! program fills and the function gives back (`language/values.md`, What
//! runs). Where `layout` of its type is stuck only at constants of the
//! definition, each copy asks it again with their values; stuck at
//! anything else, it has none (`NoLayout`, LUS6002). A key and a constant
//! are no binder of the program: they have no cell where code runs.
//!
//! **A copy demanded.** A call compiled where it stands, of a function
//! with instance binders, whose instance arguments are value forms once
//! the replay knows them, demands that copy: it is kept, with the place
//! of the call, for the end of the block (`Replayed::take_demanded`). One whose
//! arguments wait on constants of the definition is demanded by each
//! copy of the definition instead.
//!
//! **Beside a constant.** A function written inside a constant standing
//! that is not its whole value is run by the checker as the standing is
//! computed: what its body owes as code, the layouts and the copies, is
//! kept until the standing ends, and owed there only where the type of
//! the standing holds a code address (`Check::holds_code`), so that the
//! value computed may hold the function (`language/values.md`, What
//! runs). A value of any other type holds no function, and the binders of
//! a function that never reaches the program run nowhere. rustc's
//! collector walks the value a constant computes and not its MIR
//! (`rustc_monomorphize/src/collector.rs`, `collect_const_value`), and
//! Zig analyses a function body only where a runtime reference reaches it
//! (`Zcu.ensureFuncBodyAnalysisQueued`).
//!
//! Time: O(1) for each event, beside `layout` of the type of each binder
//! and the arguments of each call read, and the walk of the type of each
//! standing a function stood beside. Space: the copies demanded, and what
//! the functions beside a standing in work owe.

use super::{Analysis, Entered, Paths, Rule};
use crate::action::ActionForRules;
use crate::constant::ConstantForRules;
use crate::constant::CountReads;
use crate::layer::Counting;
use crate::log::Event;
use crate::log::Given;
use crate::value::Head;
use crate::value::Mention;
use crate::value::{Origin, RigidNode, Value};
use luminus_rules_block_in_work::run::FaultKind;
use luminus_rules_block_in_work::run::Refusal;
use luminus_rules_block_in_work::run::Spot;
use luminus_rules_block_in_work::run::Wrong;
use luminus_rules_conversion::checked::ComputedArgument;
use luminus_rules_conversion::class::Held;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::CheckedForRules;
use luminus_rules_conversion::rules_only::KnownForRules;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_rules_layout::rules_only::LayoutForRules;
use luminus_terms::Class;
use luminus_terms::Declaration;
use luminus_terms::Kind;
use luminus_terms::Kinded;
use luminus_terms::Term;
use luminus_values::value::ValueForm;

pub(super) struct Compiled {
    /// The member `layout`, once asked: none where the run has none, and
    /// no layout is asked then.
    layout: Option<Option<RigidNode>>,
    /// What the functions beside the constant standing in work owe as
    /// code, owed where it ends only if its type holds a code address.
    beside: Vec<Owed>,
}

/// What a body owes as code: the layout of a binder's type, or of a
/// result's, which names no local; or a copy demanded.
enum Owed {
    Layout {
        type_: Value,
        local: Option<crate::value::Local>,
        place: luminus_rules_block_in_work::run::Spot,
    },
    Copy(crate::replay::compiled::Demanded),
}

impl Compiled {
    pub(super) fn new() -> Self {
        Self {
            layout: None,
            beside: Vec::new(),
        }
    }

    /// Asks what is owed: a layout of a binder's type, or a copy kept for
    /// the end of the block.
    fn owe<'s>(&mut self, check: &mut Counting<'_, 's>, blamed: &mut Spot, owed: Owed) -> Rule<()> {
        match owed {
            Owed::Layout {
                type_,
                local,
                place,
            } => {
                let Some(layout) = self.layout(check)? else {
                    return Ok(());
                };
                if !check.has_layout(layout, type_)? {
                    *blamed = place;
                    check
                        .count
                        .faults_mut()
                        .fault_at(place, FaultKind::NoLayout, local, None);
                }
            }
            Owed::Copy(demanded) => check.count.replayed_mut().demanded.push(demanded),
        }
        Ok(())
    }

    fn layout<'s>(&mut self, check: &mut Counting<'_, 's>) -> Result<Option<RigidNode>, Wrong> {
        if let Some(layout) = self.layout {
            return Ok(layout);
        }
        let layout = check.converting().layout_member()?;
        self.layout = Some(layout);
        Ok(layout)
    }
}

impl<'s> Analysis<'s> for Compiled {
    // tidy(decides origin_constant): a key has no cell in the frame, so no layout is asked of it
    fn bound(
        &mut self,
        check: &mut Counting<'_, 's>,
        paths: &Paths,
        blamed: &mut Spot,
        _events: &[Event],
        _index: usize,
    ) -> Rule<()> {
        let Some(binder) = paths.binders.last() else {
            return Ok(());
        };
        if !matches!(binder.held, Held::Linear | Held::Free) || !paths.here().compiled_code() {
            return Ok(());
        }
        let local = binder.local;
        if matches!(check.machine.region()[local].origin(), Origin::Constant) {
            return Ok(());
        }
        let owed = Owed::Layout {
            type_: check.machine.region()[local].type_(),
            local: Some(local),
            place: binder.place,
        };
        match paths.beside() {
            Some(_) => {
                self.beside.push(owed);
                Ok(())
            }
            None => self.owe(check, blamed, owed),
        }
    }

    fn result_entered(
        &mut self,
        check: &mut Counting<'_, 's>,
        paths: &Paths,
        blamed: &mut Spot,
        type_: Value,
        place: luminus_rules_block_in_work::run::Spot,
    ) -> Rule<()> {
        if !paths.here().compiled_code() {
            return Ok(());
        }
        let owed = Owed::Layout {
            type_,
            local: None,
            place,
        };
        match paths.beside() {
            Some(_) => {
                self.beside.push(owed);
                Ok(())
            }
            None => self.owe(check, blamed, owed),
        }
    }

    fn left(
        &mut self,
        check: &mut Counting<'_, 's>,
        paths: &Paths,
        blamed: &mut Spot,
        _events: &[Event],
        entered: Entered,
    ) -> Rule<()> {
        let Some(standing) = paths.standing_of(entered) else {
            return Ok(());
        };
        if self.beside.is_empty() {
            return Ok(());
        }
        let owed = std::mem::take(&mut self.beside);
        if check.holds_code(standing.type_)? {
            for owed in owed {
                self.owe(check, blamed, owed)?;
            }
        }
        Ok(())
    }

    fn event(
        &mut self,
        check: &mut Counting<'_, 's>,
        paths: &Paths,
        blamed: &mut Spot,
        events: &[Event],
        index: usize,
    ) -> Rule<()> {
        let Event::Copy {
            function,
            arguments,
            member,
            place,
        } = events[index]
        else {
            return Ok(());
        };
        if !paths.here().compiled_code() {
            return Ok(());
        }
        let mut values: Vec<Value> = Vec::with_capacity(arguments.count() as usize);
        for position in 0..arguments.count() {
            let value = check
                .machine
                .region()
                .argument(arguments, position)
                .ok_or(Wrong::malformed())?;
            values.push(value);
        }
        if let Some(copy) = check.demanded(function, &values, false)? {
            let owed = Owed::Copy((copy, member, place));
            match paths.beside() {
                Some(_) => self.beside.push(owed),
                None => self.owe(check, blamed, owed)?,
            }
        }
        Ok(())
    }
}

impl<'s> Counting<'_, 's> {
    /// Whether a value that is not known waits on a constant of the
    /// definition in work, which each copy gives a value: it is one, or
    /// its head is one (a call through a key, a `match` on one), or it is
    /// a call that does not unfold, a former or a tuple type, and names
    /// one. An unknown is a fault here, not a value with no layout: only
    /// the replay of what is finished asks (the search's driver runs the
    /// uses alone, `replay.rs`, `each!`), and its answer is said to the
    /// program (LUS6002), so one that a later solution would change may
    /// not be given. No program reaches it. O(the value).
    // tidy(decides spine_step): whether the head of a value a copy computes is a constant
    fn waits_on_constant(&mut self, value: Value) -> Result<bool, Wrong> {
        Ok(
            match self
                .converting()
                .weak_head(value)?
                .as_it_stands_or_fault()?
            {
                ValueForm::Local(local) => self.is_constant(local),
                ValueForm::Neutral(neutral) => {
                    let mut at = neutral;
                    while let Some(of) = self.machine.region()[at].of() {
                        at = of;
                    }
                    match self.machine.region()[at].head() {
                        Head::Local(local) => self.is_constant(local),
                        Head::Definition(_) | Head::Member(_) => self.names_a_constant(value)?,
                        Head::Unknown(_) => return Err(Wrong::malformed()),
                        Head::Cast(_)
                        | Head::Ap(_)
                        | Head::Decided(_)
                        | Head::Unopened(_)
                        | Head::Join(..) => false,
                    }
                }
                // A former at arguments that are not known, as a fixed
                // integer of a sign that is a key, and a tuple type whose
                // fields are.
                ValueForm::Rigid(_) | ValueForm::Constructed(_) | ValueForm::TupleType(_) => {
                    self.names_a_constant(value)?
                }
                ValueForm::Sort(..)
                | ValueForm::FunctionType(_)
                | ValueForm::Function(_)
                | ValueForm::Tuple(_)
                | ValueForm::Suspended(_)
                | ValueForm::Over(_)
                | ValueForm::Literal(_) => false,
                ValueForm::Unknown(_) => return Err(Wrong::malformed()),
            },
        )
    }

    /// Whether a value names a constant of the definition in work, which
    /// only a copy of it gives a value.
    fn names_a_constant(&mut self, value: Value) -> Result<bool, Wrong> {
        let named = self.locals_named(value)?;
        Ok(named.into_iter().any(|local| self.is_constant(local)))
    }
}

/// A copy a call demanded: the copy, the member whose body holds the
/// call, and the place of the call.
pub(crate) type Demanded = (Copy, Option<luminus_terms::Member>, Spot);

/// A copy: a definition that runs, and the value of each of its instance
/// binders, by position; none for a binder that is not one.
#[derive(Clone, Debug)]
pub struct Copy {
    pub mention: Mention,
    pub values: Vec<Option<Value>>,
}

/// What of this module the layers of the rules above the count run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export it.
/// Each method is written once, in the `impl` below.
pub trait CompiledForRules<'s> {
    /// The copy a call demands: its callee a definition whose function
    /// runs and has instance binders, and each argument of an instance
    /// binder a value form. None for any other call. In the walk of a
    /// build, which starts at `main`, a definition that runs or a
    /// declared function, with no instance binder, is demanded too, as
    /// the copy whose every value is none; given fewer arguments, as a definition named as a value is,
    /// each binder left is none where no value chooses it.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    fn demanded(
        &mut self,
        function: Value,
        arguments: &[Value],
        in_build: bool,
    ) -> Result<Option<Copy>, Wrong>;

    /// The definition a function value names, with no argument given.
    fn definition_named(&mut self, function: Value) -> Result<Option<Mention>, Wrong>;

    /// The body of a definition whose value is a function that runs.
    fn runs(&mut self, mention: Mention) -> Result<Option<Term>, Wrong>;

    /// Whether a type that a binder in the program holds has a layout:
    /// laid out, or stuck only at constants of the definition in work,
    /// which each copy gives values (`language/compilation.md`, Layout).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    fn has_layout(&mut self, layout: RigidNode, type_: Value) -> Result<bool, Wrong>;

    /// Whether a part given `to` a binder of `type_` and `mark`, inside a
    /// value held as `enclosing` says, is code in a copy, and how a value
    /// given there is held: none where it is erased. It is the one rule
    /// of the count (`held_standing`), asked where a copy's code stands,
    /// outside a tracked function, at the copy's values.
    ///
    /// # Errors
    ///
    /// What reading the class refuses, `Stuck` where it waits.
    fn held_where_given(
        &mut self,
        enclosing: Held,
        type_: Value,
        mark: Option<Class>,
        to: Given,
    ) -> Rule<Option<Held>>;
}

impl<'s> CompiledForRules<'s> for Counting<'_, 's> {
    fn held_where_given(
        &mut self,
        enclosing: Held,
        type_: Value,
        mark: Option<Class>,
        to: Given,
    ) -> Rule<Option<Held>> {
        Ok(self
            .held_standing(false, enclosing, type_, mark, to)?
            .map(|(_, held)| held))
    }

    fn demanded(
        &mut self,
        function: Value,
        arguments: &[Value],
        in_build: bool,
    ) -> Result<Option<Copy>, Wrong> {
        let mention = match self.definition_named(function)? {
            Some(mention) => mention,
            // A declared function crosses at the values it is given.
            None => match self
                .machine
                .force(self.writer, function)?
                .as_it_stands_or_fault()?
                .rigid()
            {
                Some(rigid)
                    if self.machine.region()[rigid].arguments().is_none()
                        && self
                            .machine
                            .declaration(self.writer, self.machine.region()[rigid].global())
                            .and_then(Declaration::external)
                            .is_some() =>
                {
                    self.machine.region()[rigid].mention()
                }
                Some(_) | None => return Ok(None),
            },
        };
        let external = self
            .machine
            .declaration(self.writer, mention.global())
            .and_then(Declaration::external)
            .is_some();
        if !external && self.runs(mention)?.is_none() {
            return Ok(None);
        }
        let type_ = self.machine.declared_type(self.writer, mention)?;
        // A declared type, read where the replay reads a finished
        // statement.
        let Some(closure) = self
            .converting()
            .weak_head(type_)?
            .as_it_stands_or_fault()?
            .function_type()
        else {
            return Ok(None);
        };
        let mut telescope = self.converting().telescope_of(closure)?;
        let mut values = Vec::with_capacity(arguments.len());
        let mut any = false;
        for &argument in arguments {
            if telescope.given() >= telescope.count() {
                return Ok(None);
            }
            let binder = self.converting().next_binder(&telescope)?;
            let type_ = self.converting().parameter(&telescope)?;
            let stuck =
                match self
                    .converting()
                    .computed_argument(telescope.kind(), &binder, type_)?
                {
                    ComputedArgument::Held => None,
                    ComputedArgument::Closed => Some(self.stuck_at(argument, Some(type_))),
                    // A type is the copy's up to the variables of the program
                    // it mentions, erased in it: the copy reads each as a
                    // variable it knows nothing of.
                    ComputedArgument::UpToVariables => {
                        Some(self.stuck_up_to_variables(argument, Some(type_)))
                    }
                };
            match stuck {
                None => values.push(None),
                Some(stuck) => {
                    match stuck {
                        Ok(None) if !self.names_a_constant(argument)? => {}
                        Ok(_) => return Ok(None),
                        Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => {
                            return Err(wrong);
                        }
                        Err(Refusal::Stuck(_)) => return Ok(None),
                    }
                    values.push(Some(argument));
                    any = true;
                }
            }
            self.converting().give(&mut telescope, argument)?;
        }
        if any {
            return Ok(Some(Copy { mention, values }));
        }
        if !in_build {
            return Ok(None);
        }
        while telescope.given() < telescope.count() {
            let binder = self.converting().next_binder(&telescope)?;
            let type_ = self.converting().parameter(&telescope)?;
            if self
                .converting()
                .computed_argument(telescope.kind(), &binder, type_)?
                .computed()
            {
                return Ok(None);
            }
            values.push(None);
            self.converting().bind(&mut telescope)?;
        }
        Ok(Some(Copy { mention, values }))
    }

    fn definition_named(&mut self, function: Value) -> Result<Option<Mention>, Wrong> {
        // As written: its head opened would be the function it is.
        Ok(
            match self
                .machine
                .force(self.writer, function)?
                .as_it_stands_or_fault()?
                .neutral()
            {
                Some(neutral) => {
                    let node = self.machine.region()[neutral];
                    match (node.head(), node.elimination()) {
                        (Head::Definition(mention), None) => Some(mention),
                        _ => None,
                    }
                }
                None => None,
            },
        )
    }

    fn runs(&mut self, mention: Mention) -> Result<Option<Term>, Wrong> {
        let Some((_, body)) = self
            .machine
            .declaration(self.writer, mention.global())
            .and_then(Declaration::definition)
        else {
            return Ok(None);
        };
        Ok(matches!(
            self.machine
                .form(self.writer, mention.reading(), body)
                .function(),
            Some((Kinded::Is(Kind::Runs), _, _))
        )
        .then_some(body))
    }

    fn has_layout(&mut self, layout: RigidNode, type_: Value) -> Result<bool, Wrong> {
        let Some(words) = self.converting().layout_words(layout)? else {
            return Ok(true);
        };
        let mut laying = luminus_rules_layout::Laying::keeping_stuck();
        let laid = self.converting().laid(words, type_, &mut laying);
        let stuck = laying.stuck.unwrap_or_default();
        if laid?.is_some() {
            return Ok(true);
        }
        // Stuck only where what it read waits on a constant.
        if stuck.at.is_empty() {
            return Ok(false);
        }
        for value in stuck.at {
            if !self.waits_on_constant(value)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

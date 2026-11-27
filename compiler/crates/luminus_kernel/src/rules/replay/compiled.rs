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
//! of the call, for the end of the block (`Count::demanded`). One whose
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

use super::{Analysis, At, Entered, Paths, Rule};
use crate::rules::check::Check;
use crate::rules::class::Held;
use crate::rules::count::{Event, FaultKind};
use crate::rules::run::Wrong;
use crate::rules::value::{Origin, RigidNode, Value};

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
        local: Option<crate::rules::value::Local>,
        place: crate::rules::count::Spot,
    },
    Copy(crate::rules::copies::Demanded),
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
    fn owe<'s>(&mut self, check: &mut Check<'s>, owed: Owed) -> Rule<()> {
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
                    check.count.place = place;
                    check.fault(FaultKind::NoLayout, local, None);
                }
            }
            Owed::Copy(demanded) => check.count.demanded.push(demanded),
        }
        Ok(())
    }

    fn layout<'s>(&mut self, check: &mut Check<'s>) -> Result<Option<RigidNode>, Wrong> {
        if let Some(layout) = self.layout {
            return Ok(layout);
        }
        let layout = check.layout_member()?;
        self.layout = Some(layout);
        Ok(layout)
    }
}

impl<'s> Analysis<'s> for Compiled {
    fn bound(
        &mut self,
        check: &mut Check<'s>,
        paths: &Paths,
        _events: &[Event],
        _index: usize,
    ) -> Rule<()> {
        let Some(binder) = paths.binders.last() else {
            return Ok(());
        };
        if !matches!(binder.held, Held::Linear | Held::Free)
            || !paths.runs()
            || paths.tracked()
            || paths.checked()
        {
            return Ok(());
        }
        let local = binder.local;
        if matches!(check.state.region.locals[local.0].origin, Origin::Constant) {
            return Ok(());
        }
        let owed = Owed::Layout {
            type_: check.state.region.locals[local.0].type_,
            local: Some(local),
            place: binder.place,
        };
        match paths.beside() {
            Some(_) => {
                self.beside.push(owed);
                Ok(())
            }
            None => self.owe(check, owed),
        }
    }

    fn result_entered(
        &mut self,
        check: &mut Check<'s>,
        paths: &Paths,
        type_: Value,
        place: crate::rules::count::Spot,
    ) -> Rule<()> {
        if !paths.runs() || paths.tracked() || paths.checked() {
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
            None => self.owe(check, owed),
        }
    }

    fn left(
        &mut self,
        check: &mut Check<'s>,
        paths: &Paths,
        events: &[Event],
        entered: Entered,
    ) -> Rule<()> {
        if !matches!(entered.at, At::Checked)
            || paths.standing_of(entered).is_none()
            || self.beside.is_empty()
        {
            return Ok(());
        }
        let owed = std::mem::take(&mut self.beside);
        let type_ = match events[entered.event as usize] {
            Event::EnterConstant { type_, .. } => type_,
            _ => return Err(Wrong::Malformed.into()),
        };
        if check.holds_code(type_)? {
            for owed in owed {
                self.owe(check, owed)?;
            }
        }
        Ok(())
    }

    fn event(
        &mut self,
        check: &mut Check<'s>,
        paths: &Paths,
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
        if !paths.runs() || paths.tracked() || paths.checked() {
            return Ok(());
        }
        let mut values: Vec<Value> = Vec::with_capacity(arguments.count as usize);
        for position in 0..arguments.count {
            let value = check
                .state
                .region
                .value(arguments.start + position)
                .ok_or(Wrong::Malformed)?;
            values.push(value);
        }
        if let Some(copy) = check.demanded(function, &values)? {
            let owed = Owed::Copy((copy, member, place));
            match paths.beside() {
                Some(_) => self.beside.push(owed),
                None => self.owe(check, owed)?,
            }
        }
        Ok(())
    }
}

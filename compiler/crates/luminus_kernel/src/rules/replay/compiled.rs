//! What is compiled, as the replay finds it (`language/compilation.md`,
//! Layout and Instances; `copies.rs`).
//!
//! **A layout.** Each binder that runs, held `linear` or `free` where code
//! runs, has a layout: a parameter, a local, a field, a binder of a join
//! point. Where `layout` of its type is stuck only at constants of the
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
//! Time: O(1) for each event, beside `layout` of the type of each binder
//! and the arguments of each call read. Space: the copies demanded.

use super::{Analysis, Paths, Rule};
use crate::rules::check::Check;
use crate::rules::class::Held;
use crate::rules::count::{Event, FaultKind};
use crate::rules::run::{Run, Wrong};
use crate::rules::value::{Origin, RigidNode, Value};

pub(super) struct Compiled {
    /// The member `layout`, once asked: none where the run has none, and
    /// no layout is asked then.
    layout: Option<Option<RigidNode>>,
}

impl Compiled {
    pub(super) fn new() -> Self {
        Self { layout: None }
    }

    fn layout<'s, R: Run<'s>>(
        &mut self,
        check: &mut Check<'s, R>,
    ) -> Result<Option<RigidNode>, Wrong> {
        if let Some(layout) = self.layout {
            return Ok(layout);
        }
        let layout = check.layout_member()?;
        self.layout = Some(layout);
        Ok(layout)
    }
}

impl<'s, R: Run<'s>> Analysis<'s, R> for Compiled {
    fn bound(
        &mut self,
        check: &mut Check<'s, R>,
        paths: &Paths<R::Unknown, R::Place>,
        _events: &mut [Event<R::Unknown, R::Place>],
        _index: usize,
    ) -> Rule<'s, (), R> {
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
        let node = check.state.region.locals[local.0];
        if matches!(node.origin, Origin::Constant) {
            return Ok(());
        }
        let Some(layout) = self.layout(check)? else {
            return Ok(());
        };
        if !check.has_layout(layout, node.type_)? {
            check.count.place = binder.place;
            check.fault(FaultKind::NoLayout, Some(local), None);
        }
        Ok(())
    }

    fn event(
        &mut self,
        check: &mut Check<'s, R>,
        paths: &Paths<R::Unknown, R::Place>,
        events: &mut [Event<R::Unknown, R::Place>],
        index: usize,
    ) -> Rule<'s, (), R> {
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
        let mut values: Vec<Value<R::Unknown>> = Vec::with_capacity(arguments.count as usize);
        for position in 0..arguments.count {
            let value = check
                .state
                .region
                .value(arguments.start + position)
                .ok_or(Wrong::Malformed)?;
            values.push(value);
        }
        if let Some(copy) = check.demanded(function, &values)? {
            check.count.demanded.push((copy, member, place));
            // The block states it read `layout` while a statement is in
            // work, where what it writes has a place: each copy asks it
            // when the block ends.
            self.layout(check)?;
        }
        Ok(())
    }
}

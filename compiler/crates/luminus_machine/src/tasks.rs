//! The table of the tasks, and the tasks in the order of their places.
//!
//! In the order of the source, each step asks for the earliest task inside
//! each attempt opened in that order (`held_from`). The tasks are kept in
//! the order of their places, so that is the first one inside: no step
//! scans every task. Only a task that was written moves in that order,
//! and every write of a task goes through the table (`get_mut`, `insert`,
//! `remove`, `restore`), which notes the task. The order takes up the
//! tasks noted where it is read: no write can move a task without the
//! order hearing of it.
//!
//! Time: O(1) to note a write. Where the order is read, for each task
//! written since, O(log n) comparisons of places and O(n) to move the
//! list, n the tasks in the order; then O(the tasks before the first one
//! inside the space asked). Space: a place for each task.

use luminus_structures::{Map, Slots};

use crate::TaskId;
use crate::names::{Names, Place};
use crate::task::{State, Task};

/// The tasks, by their handles, and which were written since the order
/// last read them.
pub(crate) struct Tasks {
    slots: Slots<Task>,
    written: Vec<TaskId>,
}

impl Tasks {
    /// The tasks of `slots`, each one noted.
    pub(crate) fn of(slots: Slots<Task>) -> Tasks {
        let written = slots.ids().collect();
        Tasks { slots, written }
    }

    pub(crate) fn get(&self, id: TaskId) -> Option<&Task> {
        self.slots.get(id)
    }

    pub(crate) fn get_mut(&mut self, id: TaskId) -> Option<&mut Task> {
        self.written.push(id);
        self.slots.get_mut(id)
    }

    pub(crate) fn insert(&mut self, task: Task) -> TaskId {
        let id = self.slots.insert(task);
        self.written.push(id);
        id
    }

    pub(crate) fn remove(&mut self, id: TaskId) -> Option<Task> {
        self.written.push(id);
        self.slots.remove(id)
    }

    pub(crate) fn restore(&mut self, id: TaskId, task: Task) {
        self.written.push(id);
        self.slots.restore(id, task);
    }

    pub(crate) fn ids(&self) -> impl Iterator<Item = TaskId> + '_ {
        self.slots.ids()
    }

    /// The tasks written since this was last read.
    pub(crate) fn take_written(&mut self) -> Vec<TaskId> {
        std::mem::take(&mut self.written)
    }
}

/// The tasks that may be the earliest inside a space, every live task but
/// those that wait for an attempt they opened, in the order of their
/// places, and of their handles at one place: a list kept sorted by the
/// order of places, which reads two runs by the language's order of their
/// values (`Machine::earlier`).
#[derive(Default)]
pub(crate) struct ByPlace {
    order: Vec<(Place, TaskId)>,
    /// Where each task in the order stands.
    places: Map<TaskId, Place>,
}

impl ByPlace {
    /// The tasks `written` put where they now stand, `tasks` read as they
    /// are; a task written where it stood stays. `before` is the order of
    /// two places.
    pub(crate) fn take_up(
        &mut self,
        mut written: Vec<TaskId>,
        tasks: &Tasks,
        names: &Names,
        before: &dyn Fn(Place, Place) -> bool,
    ) {
        written.sort_unstable();
        written.dedup();
        for id in written {
            let now = tasks
                .get(id)
                .filter(|task| !matches!(task.state, State::Waiting(_)))
                .map(|task| task.context.place);
            if let (Some(now), Some(place)) = (now, self.places.get(&id))
                && names.same_place(now, *place)
            {
                continue;
            }
            if self.places.remove(&id).is_some() {
                let at = self
                    .order
                    .iter()
                    .position(|(_, other)| *other == id)
                    .expect("a task in the order");
                self.order.remove(at);
            }
            let Some(now) = now else {
                continue;
            };
            let at = self.order.partition_point(|(place, other)| {
                before(*place, now) || (!before(now, *place) && *other < id)
            });
            self.order.insert(at, (now, id));
            self.places.insert(id, now);
        }
    }

    /// The earliest task for which `inside` holds, the one with the least
    /// handle at its place, as of the last `take_up`.
    pub(crate) fn first(&self, inside: impl Fn(TaskId) -> bool) -> Option<TaskId> {
        self.order.iter().map(|(_, id)| *id).find(|id| inside(*id))
    }
}

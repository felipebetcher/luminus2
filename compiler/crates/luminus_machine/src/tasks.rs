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
//! Time: O(1) to note a write. Where the order is read, O(log n · the
//! depth of a place) for each task written since, n the tasks in the
//! order; then O(the tasks before the first one inside the space asked).
//! Space: the steps of each task's place.

use std::collections::BTreeSet;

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
}

/// The tasks that may be the earliest inside a space, every live task but
/// those that wait for an attempt they opened, in the order of their
/// places, outermost step first, and of their handles at one place.
#[derive(Default)]
pub(crate) struct ByPlace {
    order: BTreeSet<(Vec<u32>, TaskId)>,
    /// Where each task in the order stands: its place, and its steps.
    places: Map<TaskId, (Place, Vec<u32>)>,
}

impl ByPlace {
    /// The tasks written since the last read put where they now stand; a
    /// task written where it stood stays.
    pub(crate) fn take_up(&mut self, tasks: &mut Tasks, names: &Names) {
        let mut written = std::mem::take(&mut tasks.written);
        written.sort_unstable();
        written.dedup();
        for id in written {
            let now = tasks
                .get(id)
                .filter(|task| !matches!(task.state, State::Waiting(_)))
                .map(|task| task.context.place);
            if let (Some(now), Some((place, _))) = (now, self.places.get(&id))
                && names.same_place(now, *place)
            {
                continue;
            }
            if let Some((_, steps)) = self.places.remove(&id) {
                self.order.remove(&(steps, id));
            }
            let Some(now) = now else {
                continue;
            };
            let mut steps = names.steps(now);
            steps.reverse();
            self.order.insert((steps.clone(), id));
            self.places.insert(id, (now, steps));
        }
    }

    /// The earliest task for which `inside` holds, the one with the least
    /// handle at its place, as of the last `take_up`.
    pub(crate) fn first(&self, inside: impl Fn(TaskId) -> bool) -> Option<TaskId> {
        self.order.iter().map(|(_, id)| *id).find(|id| inside(*id))
    }
}

//! Classes and the count of uses as the language has them
//! (`language/theory.md`, Classes, Where marks are written, The class): a
//! state of the kernel, which the engine knows nothing of.
//!
//! **The class of a type** answers two questions, each yes, no or not
//! known: is a value of it in the program, and is it used once. It comes
//! from the type, never from a binder. A binder **holds** its value by
//! its mark and the class of its type; a type whose class is not known
//! counts as used once in the body that is generic in it, and each call
//! reads the class of the type it gives.
//!
//! **A log, then one replay.** The rules of typing do not count. Each
//! writes what it knows as an event: the position it gives a part, a
//! binder it opens, a use, the start and the end of a branch. When a
//! definition is whole, `replay` reads the log once. A position decides
//! what a use inside it is: nothing where it is erased, one use where it
//! runs or is tracked, a copy where it flows into a binder held `free`.
//! Each binder held once has one slot, which a use fills.
//!
//! An event names a variable by how many binders stand between, so the
//! events of a term that mentions no variable read the same wherever the
//! term stands. The engine keeps them with the answer of such a term
//! as one part of the log (`Entry::Kept`), and the replay reads a kept
//! part once for each position it is entered from.
//!
//! Time: O(1) for each event logged and for each event replayed; a
//! `match` costs the uses its branches write. Space: one event for each
//! part written, one slot for each open binder.

use crate::engine::{Entry, List, Map};

/// A mark on a binder or on `Type`, and the class a declared type states.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Class {
    Free,
    Linear,
    Tracked,
    Ghost,
}

/// An answer about a type that may depend on what its variables stand
/// for.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Answer {
    No,
    Maybe,
    Yes,
}

/// The class of a type.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct TypeClass {
    pub in_program: Answer,
    pub used_once: Answer,
}

impl TypeClass {
    pub const FREE: TypeClass = TypeClass { in_program: Answer::Yes, used_once: Answer::No };
    pub const LINEAR: TypeClass = TypeClass { in_program: Answer::Yes, used_once: Answer::Yes };
    pub const TRACKED: TypeClass = TypeClass { in_program: Answer::No, used_once: Answer::Yes };
    pub const GHOST: TypeClass = TypeClass { in_program: Answer::No, used_once: Answer::No };
    pub const UNKNOWN: TypeClass = TypeClass { in_program: Answer::Maybe, used_once: Answer::Maybe };

    /// The class a declared type states.
    pub fn stated(class: Class) -> TypeClass {
        match class {
            Class::Free => Self::FREE,
            Class::Linear => Self::LINEAR,
            Class::Tracked => Self::TRACKED,
            Class::Ghost => Self::GHOST,
        }
    }

    /// The class of a variable whose type is a sort with this mark: what
    /// the sort selects, and no more.
    pub fn selected(mark: Option<Class>) -> TypeClass {
        match mark {
            None => Self::UNKNOWN,
            Some(Class::Linear) => TypeClass { in_program: Answer::Yes, used_once: Answer::Maybe },
            Some(Class::Tracked) => TypeClass { in_program: Answer::No, used_once: Answer::Maybe },
            Some(class) => Self::stated(class),
        }
    }

    /// Whether the class is one the sort with this mark holds.
    pub fn belongs(self, mark: Option<Class>) -> bool {
        match mark {
            None => true,
            Some(Class::Free) => self == Self::FREE,
            Some(Class::Ghost) => self == Self::GHOST,
            Some(Class::Linear) => self.in_program == Answer::Yes,
            Some(Class::Tracked) => self.in_program == Answer::No,
        }
    }

    /// What a binder of a mark adds to the class of its type.
    pub fn marked(self, mark: Option<Class>) -> TypeClass {
        match mark {
            Some(Class::Ghost) => Self::GHOST,
            Some(Class::Tracked) => TypeClass { in_program: Answer::No, used_once: self.used_once },
            Some(Class::Linear) => TypeClass { in_program: self.in_program, used_once: Answer::Yes },
            _ => self,
        }
    }

    /// Whether the type is known to be used once.
    pub fn known_used_once(self) -> bool {
        self.used_once == Answer::Yes || self == TypeClass { in_program: Answer::No, used_once: Answer::Maybe }
    }
}

/// How a binder holds its value.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Held {
    Free,
    Linear,
    Tracked,
    Ghost,
}

impl Held {
    /// How a binder of a mark holds a value of a class. What is not known
    /// counts as yes: a generic body counts its type as used once.
    pub fn of(mark: Option<Class>, class: TypeClass) -> Held {
        match mark {
            Some(Class::Ghost) => Held::Ghost,
            Some(Class::Tracked) if class.used_once != Answer::No => Held::Tracked,
            Some(Class::Tracked) => Held::Ghost,
            Some(Class::Linear) => Held::Linear,
            Some(Class::Free) => Held::Free,
            None => match (class.in_program != Answer::No, class.used_once != Answer::No) {
                (true, true) => Held::Linear,
                (true, false) => Held::Free,
                (false, true) => Held::Tracked,
                (false, false) => Held::Ghost,
            },
        }
    }

    fn once(self) -> bool {
        matches!(self, Held::Linear | Held::Tracked)
    }
}

/// What a function is at runtime.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Kind {
    /// It is code.
    Runs,
    /// It is a lemma, a family or a function of specification: nothing of
    /// it is in the program, and nothing in its body is counted. Its
    /// binders and its result make it so.
    Erased,
    /// It is erased because it is written `ghost function`.
    Ghost,
}

impl Kind {
    pub fn erased(self) -> bool {
        self != Kind::Runs
    }
}

/// What a rule of typing writes down.
#[derive(Clone, Debug)]
pub enum Event {
    /// A part given to a binder of a function that runs.
    EnterHeld {
        class: TypeClass,
        mark: Option<Class>,
    },
    /// A part where nothing counts: a type, or an argument of an erased
    /// function.
    EnterErased,
    /// The function of a call.
    EnterCallee,
    /// What a `match` looks at: the class of its type, and how many
    /// constructors the type has.
    EnterTaken {
        class: TypeClass,
        constructors: u32,
    },
    /// The body of a function, whose value is its result.
    EnterResult {
        class: TypeClass,
    },
    Leave,
    /// A function begins: a binder opens after it.
    Function {
        kind: Kind,
    },
    EndFunction,
    /// A binder opens.
    Bind {
        class: TypeClass,
        mark: Option<Class>,
    },
    /// A variable is used: how many binders stand between.
    Use {
        index: u32,
    },
    Branches,
    Branch,
    /// A branch ends, with as many binders as it opened.
    EndBranch {
        bound: u32,
    },
    EndBranches,
}

/// What the rules of typing wrote of the block in work: a state of the
/// kernel.
pub type Log = List<Event>;

/// Why the count refuses.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Fault {
    UsedTwice,
    NeverUsed,
    BranchesDisagree,
    /// A value used once flows into a binder held `free`.
    Copied,
    /// An erased value is used where a value must exist.
    ErasedUsed,
    /// A token is given where a value must exist in the program.
    TokenWhereValueRuns,
    /// A `match` that runs looks at a value that is not in the program,
    /// whose type has several constructors.
    NothingToLookAt,
}

impl Fault {
    pub fn says(self) -> &'static str {
        match self {
            Fault::UsedTwice => "a value used once is used again",
            Fault::NeverUsed => "a value used once is not used",
            Fault::BranchesDisagree => "a value used once is used by a branch and not by another",
            Fault::Copied => "a value used once flows into a binder held free",
            Fault::ErasedUsed => "an erased value is used where a value must exist",
            Fault::TokenWhereValueRuns => "a token is given where a value must exist in the program",
            Fault::NothingToLookAt => "a match that runs looks at a value that is not in the program",
        }
    }
}

/// Where a part stands.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum At {
    Erased,
    /// It runs or is tracked: what flows here is used once.
    Once {
        tracked: bool,
    },
    /// It flows into a binder held `free`.
    Copied,
    /// It is the result of a function.
    Result,
    /// A result whose type is ghost by its class alone: nothing is
    /// counted of what flows here.
    Unheld,
    Callee,
    Taken,
}

struct Slot {
    held: Held,
    /// Whether a use filled it.
    used: bool,
}

/// The branches of one `match`, while they are read.
struct Meeting {
    /// How many binders were open before the `match`.
    outer: usize,
    /// The outer slots the first branch that ended filled.
    agreed: Option<Vec<usize>>,
    /// Where the uses of the branch being read begin.
    start: usize,
}

/// The state of one reading of a log.
#[derive(Default)]
struct Replay {
    positions: Vec<At>,
    slots: Vec<Slot>,
    /// The slots filled, in order.
    filled: Vec<usize>,
    meetings: Vec<Meeting>,
    /// The kept parts read with no fault, by the position they stood in.
    passed: Map<(*const Entry<Event>, At), ()>,
}

/// Reads a log once, from a position that runs. The first fault, if any.
pub fn replay(events: &[Entry<Event>]) -> Result<(), Fault> {
    let mut replay = Replay::default();
    replay.positions.push(At::Result);
    replay.read(events)
}

impl Replay {
    fn flow(&self) -> At {
        *self.positions.last().expect("a part stands somewhere")
    }

    fn erased(&self) -> bool {
        self.flow() == At::Erased
    }

    fn read(&mut self, entries: &[Entry<Event>]) -> Result<(), Fault> {
        for entry in entries {
            let event = match entry {
                Entry::One(event) => event,
                Entry::Kept(kept) => {
                    let key = (kept.as_ptr(), self.flow());
                    if !self.passed.contains_key(&key) {
                        self.read(kept)?;
                        self.passed.insert(key, ());
                    }
                    continue;
                }
            };
            match event {
                Event::EnterErased => self.positions.push(At::Erased),
                Event::EnterCallee => self.positions.push(if self.erased() { At::Erased } else { At::Callee }),
                Event::EnterHeld { class, mark } => {
                    let at = match (self.erased(), Held::of(*mark, *class)) {
                        (true, _) | (_, Held::Ghost) => At::Erased,
                        (_, Held::Free) => At::Copied,
                        (_, Held::Linear) => At::Once { tracked: false },
                        (_, Held::Tracked) => At::Once { tracked: true },
                    };
                    self.positions.push(at);
                }
                Event::EnterResult { class } => {
                    let at = match (self.erased(), Held::of(None, *class)) {
                        (true, _) => At::Erased,
                        (_, Held::Ghost) => At::Unheld,
                        _ => At::Result,
                    };
                    self.positions.push(at);
                }
                Event::EnterTaken { class, constructors } => {
                    let runs = !matches!(self.flow(), At::Erased | At::Unheld);
                    if runs && *constructors > 1 && matches!(Held::of(None, *class), Held::Tracked | Held::Ghost) {
                        return Err(Fault::NothingToLookAt);
                    }
                    self.positions.push(if self.erased() { At::Erased } else { At::Taken });
                }
                Event::Leave | Event::EndFunction => {
                    self.positions.pop();
                    if matches!(event, Event::EndFunction) {
                        self.close(1)?;
                    }
                }
                Event::Function { kind } => {
                    self.positions.push(if self.erased() || kind.erased() { At::Erased } else { At::Result });
                }
                Event::Bind { class, mark } => {
                    let held = if self.erased() { Held::Ghost } else { Held::of(*mark, *class) };
                    self.slots.push(Slot { held, used: false });
                }
                Event::Use { index } => self.used(*index as usize)?,
                Event::Branches => self.meetings.push(Meeting { outer: self.slots.len(), agreed: None, start: self.filled.len() }),
                Event::Branch => self.meetings.last_mut().expect("a branch of a match").start = self.filled.len(),
                Event::EndBranch { bound } => {
                    self.close(*bound as usize)?;
                    self.branch_ended()?;
                }
                Event::EndBranches => {
                    let meeting = self.meetings.pop().expect("the match that ends");
                    for slot in meeting.agreed.unwrap_or_default() {
                        self.slots[slot].used = true;
                        self.filled.push(slot);
                    }
                }
            }
        }
        Ok(())
    }

    /// A use of the variable `index` binders out, where the flow stands.
    fn used(&mut self, index: usize) -> Result<(), Fault> {
        if matches!(self.flow(), At::Erased | At::Unheld) {
            return Ok(());
        }
        let slot = self.slots.len() - 1 - index;
        let held = self.slots[slot].held;
        match (self.flow(), held) {
            (At::Callee, _) | (_, Held::Free) => return Ok(()),
            (At::Taken, Held::Ghost) => return Ok(()),
            (_, Held::Ghost) => return Err(Fault::ErasedUsed),
            (At::Copied, Held::Linear) => return Err(Fault::Copied),
            (At::Copied | At::Once { tracked: false }, Held::Tracked) => return Err(Fault::TokenWhereValueRuns),
            _ => {}
        }
        if std::mem::replace(&mut self.slots[slot].used, true) {
            return Err(Fault::UsedTwice);
        }
        self.filled.push(slot);
        Ok(())
    }

    /// Closes the innermost binders: one held once must have been used.
    fn close(&mut self, bound: usize) -> Result<(), Fault> {
        for _ in 0..bound {
            let slot = self.slots.pop().expect("a binder that was opened");
            if slot.held.once() && !slot.used {
                return Err(Fault::NeverUsed);
            }
        }
        Ok(())
    }

    /// A branch ended: the outer slots it filled are emptied again, and
    /// must be those every other branch filled.
    fn branch_ended(&mut self) -> Result<(), Fault> {
        let meeting = self.meetings.last_mut().expect("a branch of a match");
        let mut used: Vec<usize> = self.filled.drain(meeting.start..).filter(|&slot| slot < meeting.outer).collect();
        used.sort_unstable();
        for &slot in &used {
            self.slots[slot].used = false;
        }
        match &meeting.agreed {
            Some(agreed) if *agreed != used => Err(Fault::BranchesDisagree),
            Some(_) => Ok(()),
            None => {
                meeting.agreed = Some(used);
                Ok(())
            }
        }
    }
}

//! Where control gets on a path (`language/syntax.md`, `match`, Usage; A
//! path that has ended): the one fold of it, which the replay runs
//! forward over a member (`replay.rs`) and the search's index runs over
//! each record with a trail (`luminus_checker_state`, `path_index.rs`).
//!
//! Control never gets past the end of a path no value reaches, a binding
//! that ends its path (rule 5, `paths.rs`, `binding_ends`), a call of a
//! join point no path of whose function ends, and a record placed whose
//! path never got to its end (`Step::Ended`, each said by its driver,
//! which knows what its event is). A function written where control never
//! gets is never made, so control never gets anywhere in its body either.
//! A branch begins where its `match` began; the `match` ends where control
//! gets only where a branch returned and control got to the `match`.
//!
//! Each step gives back what undoes it (`Undone`), which the replay drops
//! and the index keeps on its trail: the index reads a log that a
//! checkpoint taken back cuts, and a trail of undos is exact for a log
//! that is only grown and cut back to a prefix, as a backtracking solver
//! keeps its trail.
//!
//! Time: O(1) for each step and each undo. Space: a flag for each
//! function and two words for each `match` around the point.

/// Where control gets, as the steps so far read it.
#[derive(Debug, Default)]
pub(crate) struct Skeleton {
    never: bool,
    /// For each function around, whether control never got to it.
    functions: Vec<bool>,
    matches: Vec<MatchReach>,
    /// Whether no path of the function that ended last got to its end.
    function_never_returned: bool,
}

/// A `match` whose branches are read.
#[derive(Clone, Copy, Debug)]
pub(crate) struct MatchReach {
    /// Whether control never got to the `match`.
    never: bool,
    /// The branches so far that return.
    returning: u32,
}

impl MatchReach {
    /// How many of its branches return.
    #[must_use]
    pub(crate) fn returning(self) -> u32 {
        self.returning
    }
}

/// One event, as where control gets reads it.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Step {
    /// Control never gets past here (the top of the module).
    Ended,
    Function,
    FunctionEnd,
    Branches,
    Branch,
    BranchEnd,
    BranchesEnd,
}

/// What a step changed, to take it back.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Undone {
    /// Control never got past the point, where before it did or not.
    Never(bool),
    FunctionBegan,
    FunctionEnded {
        around: bool,
        inside: bool,
        last: bool,
    },
    Began,
    Branched {
        never: bool,
    },
    BranchEnded {
        returned: bool,
    },
    Ended {
        ended: MatchReach,
        never: bool,
    },
}

impl Skeleton {
    /// Whether control never gets past the point.
    #[must_use]
    pub(crate) fn never(&self) -> bool {
        self.never
    }

    /// Whether a join point whose function ended last is one no path of
    /// whose function gets to its end: a call of it ends its path.
    #[must_use]
    pub(crate) fn join_never_ends(&self) -> bool {
        self.function_never_returned
    }

    /// The innermost `match` whose branches are read.
    #[must_use]
    pub(crate) fn innermost(&self) -> Option<MatchReach> {
        self.matches.last().copied()
    }

    /// Reads one step; none where it changed nothing, as the end of a
    /// function or of a branch with none open, which no log the walk
    /// writes holds.
    pub(crate) fn step(&mut self, step: Step) -> Option<Undone> {
        Some(match step {
            Step::Ended => Undone::Never(std::mem::replace(&mut self.never, true)),
            Step::Function => {
                self.functions.push(self.never);
                Undone::FunctionBegan
            }
            Step::FunctionEnd => {
                let around = self.functions.pop()?;
                let inside = std::mem::replace(&mut self.never, around);
                let last = std::mem::replace(&mut self.function_never_returned, inside);
                Undone::FunctionEnded {
                    around,
                    inside,
                    last,
                }
            }
            Step::Branches => {
                self.matches.push(MatchReach {
                    never: self.never,
                    returning: 0,
                });
                Undone::Began
            }
            Step::Branch => {
                let open = self.matches.last()?;
                Undone::Branched {
                    never: std::mem::replace(&mut self.never, open.never),
                }
            }
            Step::BranchEnd => {
                let returned = !self.never;
                let open = self.matches.last_mut()?;
                open.returning += u32::from(returned);
                Undone::BranchEnded { returned }
            }
            Step::BranchesEnd => {
                let ended = self.matches.pop()?;
                let never = std::mem::replace(&mut self.never, ended.returning == 0 || ended.never);
                Undone::Ended { ended, never }
            }
        })
    }

    /// Takes back what a step changed, the last step first.
    pub(crate) fn undo(&mut self, undone: Undone) {
        match undone {
            Undone::Never(never) => self.never = never,
            Undone::FunctionBegan => {
                if let Some(never) = self.functions.pop() {
                    self.never = never;
                }
            }
            Undone::FunctionEnded {
                around,
                inside,
                last,
            } => {
                self.functions.push(around);
                self.never = inside;
                self.function_never_returned = last;
            }
            Undone::Began => {
                self.matches.pop();
            }
            Undone::Branched { never } => self.never = never,
            Undone::BranchEnded { returned } => {
                if let Some(open) = self.matches.last_mut() {
                    open.returning -= u32::from(returned);
                }
            }
            Undone::Ended { ended, never } => {
                self.matches.push(ended);
                self.never = never;
            }
        }
    }
}

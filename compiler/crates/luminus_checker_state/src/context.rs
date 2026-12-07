//! The parts in work around the walk, as a stack of frames for each
//! crate that keeps parts in work: the askers (`luminus_checker_unification`, `view.rs`), the
//! search for tokens (`luminus_checker_tokens`, `view.rs`) and the walk (`luminus_checker`, `walk/root.rs`),
//! each of its own kinds (`frames!`). A part whose parts in work are
//! kept by several crates pushes a frame on each, and pops them together.
//!
//! A frame is pushed where a part begins and popped where it ends, by
//! one closure (`framed`) that pops on every path what it pushed, so the
//! frames of every kind of a crate nest as the parts do. A frame that
//! outlives the function that pushes it is pushed by `push_kept`, which
//! gives a `PushedFrame` of its kind, and popped by `pop_kept`, which
//! takes it: the fuel of a measure (`luminus_checker`, `measure.rs`,
//! `begins`, popped by `given_up` or `ends`), the end of a part in work
//! (`writes.rs`, `ends_begun`, popped by `end_ends`) and the label of a
//! `type` in work (`local.rs`, `label_kept`, popped by `label_left`). A
//! `PushedFrame` is neither `Copy` nor `Clone` and only its push makes
//! one, so a pop without its push, a pop of another kind and a pop twice
//! do not compile. Where it is held between the two, as the label of a `type`
//! while the `type` is written (`definition.rs`, `type_labelled`), it is
//! held as that type. What no type holds is the order: a pop refuses a
//! frame that is not at the top, as two such frames that did not nest.
//!
//! **Kinds.** Each kind of frame is a type that is `Framed` in the frames
//! of its crate. A frame is named by its place in the stack, which stays
//! its own while it is in work, whatever is pushed above it.
//!
//! **Cost.** Each frame keeps the place of the frame of its kind that it
//! hides, and the context the innermost of each kind, as the scope keeps
//! names (`checker.rs`): pushing, popping and the innermost of a kind
//! are O(1), and the frames of a kind, innermost first, cost one step
//! each, whatever the frames of other kinds between them.
//!
//! **An attempt.** A frame is changed in place only through `change`,
//! which keeps what undoes the change while an attempt is open
//! (`luminus_structures`, `Trail`), and an attempt given up takes back
//! each change it made, last first, and the frames it pushed and did not
//! pop: O(what it changed). A part nests in an attempt or around it, so
//! no frame pushed before an attempt is popped inside it (`pop`).

/// The frames of a crate: an enum of a variant for each kind
/// (`frames!`).
pub trait Frame<'s>: Sized + 's {
    /// How many kinds.
    const KINDS: usize;
    fn kind(&self) -> usize;
}

/// A kind of frame of the frames `F`.
pub trait Framed<'s, F: Frame<'s>>: Sized + 's {
    const KIND: usize;
    fn of(frame: &F) -> Option<&Self>;
    fn of_mut(frame: &mut F) -> Option<&mut Self>;
    fn framed(self) -> F;
    fn unframed(frame: F) -> Option<Self>;
}

/// The frames of a crate, `frames!(pub Name<'s>; 0 Variant(Type), ...)`,
/// or `Name` where no kind holds a lifetime: the enum of a variant for
/// each kind, numbered from 0, with the visibility written before its
/// name, and each type `Framed` in it.
#[macro_export]
macro_rules! frames {
    ($visibility:vis $name:ident<'s>; $($kind:literal $variant:ident($type:ty),)*) => {
        $visibility enum $name<'s> {
            $($variant($type),)*
        }

        $crate::frames!(@impls $name<'s>, $name; $($kind $variant($type),)*);
    };
    ($visibility:vis $name:ident; $($kind:literal $variant:ident($type:ty),)*) => {
        $visibility enum $name {
            $($variant($type),)*
        }

        $crate::frames!(@impls $name, $name; $($kind $variant($type),)*);
    };
    (@impls $frames:ty, $name:ident; $($kind:literal $variant:ident($type:ty),)*) => {
        impl<'s> $crate::context::Frame<'s> for $frames {
            // tidy(constant): a mark: the kind of a frame, and how many kinds there are
            const KINDS: usize = [$($kind),*].len();

            fn kind(&self) -> usize {
                match self {
                    $($name::$variant(_) => $kind,)*
                }
            }
        }

        $(impl<'s> $crate::context::Framed<'s, $frames> for $type {
            // tidy(constant): a mark: the kind of a frame, and how many kinds there are
            const KIND: usize = $kind;

            // Explicit, as the frames may hold a lifetime of their own.
            #[allow(unreachable_patterns, clippy::needless_lifetimes)]
            fn of<'a>(frame: &'a $frames) -> Option<&'a Self> {
                match frame {
                    $name::$variant(it) => Some(it),
                    _ => None,
                }
            }

            #[allow(unreachable_patterns, clippy::needless_lifetimes)]
            fn of_mut<'a>(frame: &'a mut $frames) -> Option<&'a mut Self> {
                match frame {
                    $name::$variant(it) => Some(it),
                    _ => None,
                }
            }

            fn framed(self) -> $frames {
                $name::$variant(self)
            }

            #[allow(unreachable_patterns)]
            fn unframed(frame: $frames) -> Option<Self> {
                match frame {
                    $name::$variant(it) => Some(it),
                    _ => None,
                }
            }
        })*
    };
}

struct Entry<F> {
    frame: F,
    /// The frame of its kind it hides.
    hidden: Option<usize>,
}

/// What undoes a change to a frame in place.
type Undo<'s, F> = Box<dyn FnOnce(&mut F) + 's>;

pub struct Context<'s, F: Frame<'s>> {
    frames: Vec<Entry<F>>,
    innermost: Vec<Option<usize>>,
    trail: luminus_structures::Trail<(usize, Undo<'s, F>)>,
    /// How many frames stood where each attempt open began, the innermost
    /// last.
    floors: Vec<usize>,
}

impl<'s, F: Frame<'s>> Default for Context<'s, F> {
    fn default() -> Self {
        Self {
            frames: Vec::new(),
            innermost: vec![None; F::KINDS],
            trail: luminus_structures::Trail::default(),
            floors: Vec::new(),
        }
    }
}

/// A frame of the kind `T` that outlives the function that pushes it,
/// in work: its place, which only `push_kept` gives and only `pop_kept`
/// takes.
#[must_use = "a pushed frame is popped by `pop_kept`"]
pub struct PushedFrame<T> {
    at: usize,
    kind: std::marker::PhantomData<fn() -> T>,
}

impl<T> PushedFrame<T> {
    /// Where the frame stands in its stack while it is in work.
    pub fn place(&self) -> usize {
        self.at
    }
}

/// Where the context stood where an attempt began.
pub struct Mark {
    trail: luminus_structures::TrailMark,
}

/// Runs `walk` with `frame` pushed on the frames `frames` reaches, and
/// pops it once `walk` answers, on every path: the frame as `walk` left
/// it, its place while it stood, and the answer. A frame pushed here is
/// popped here, so a frame `walk` pushed so is popped before it: the pop
/// refuses only where a frame that outlives the function that pushed it
/// (`push_kept`, `pop_kept`) did not nest. O(1) beside `walk`.
pub fn framed<'s, L, F: Frame<'s>, K: Framed<'s, F>, R>(
    check: &mut L,
    frames: for<'a> fn(&'a mut L) -> &'a mut Context<'s, F>,
    frame: K,
    walk: impl FnOnce(&mut L, usize) -> R,
) -> Result<(K, R), luminus_rules::Wrong> {
    let kept = frames(check).push_kept(frame);
    let answer = walk(check, kept.place());
    let frame = frames(check).pop_kept(kept)?;
    Ok((frame, answer))
}

impl<'s, F: Frame<'s>> Context<'s, F> {
    /// Pushes a frame, whose `PushedFrame` its pop takes (`pop_kept`): a
    /// frame that outlives the function that pushes it, as the fuel of a
    /// measure that its end reads after the body (`luminus_checker`,
    /// `measure.rs`), or one `framed` pushes. O(1).
    pub fn push_kept<T: Framed<'s, F>>(&mut self, frame: T) -> PushedFrame<T> {
        let at = self.frames.len();
        let hidden = self.innermost[T::KIND].replace(at);
        self.frames.push(Entry {
            frame: frame.framed(),
            hidden,
        });
        PushedFrame {
            at,
            kind: std::marker::PhantomData,
        }
    }

    /// Pops the frame `kept` stands for. Refused, with nothing popped,
    /// where it is not at the top, as the parts did not nest, or where it
    /// was pushed before the innermost attempt open, which could not give
    /// it back. O(1).
    pub fn pop_kept<T: Framed<'s, F>>(
        &mut self,
        kept: PushedFrame<T>,
    ) -> Result<T, luminus_rules::Wrong> {
        let below_floor = self.floors.last().is_some_and(|&floor| kept.at < floor);
        if below_floor || kept.at + 1 != self.frames.len() {
            return Err(luminus_rules::Wrong::malformed());
        }
        let entry = self.frames.pop().ok_or(luminus_rules::Wrong::malformed())?;
        self.innermost[entry.frame.kind()] = entry.hidden;
        // Of the kind `T`, as `push_kept` made `kept` of the frame it
        // pushed at this place: a frame of another kind there would be
        // one an attempt given up left `kept` past, which nests no more.
        T::unframed(entry.frame).ok_or(luminus_rules::Wrong::malformed())
    }

    /// The frame at a place, which is of the kind `T`.
    pub fn get<T: Framed<'s, F>>(&self, at: usize) -> &T {
        T::of(&self.frames[at].frame).expect("a frame of its kind")
    }

    /// Changes the frame at a place, of the kind `T`, by `change`, which
    /// answers what undoes it.
    pub fn change<T: Framed<'s, F>, R>(
        &mut self,
        at: usize,
        change: impl FnOnce(&mut T) -> (R, Box<dyn FnOnce(&mut T) + 's>),
    ) -> R {
        let frame = T::of_mut(&mut self.frames[at].frame).expect("a frame of its kind");
        let (answer, undo) = change(frame);
        self.trail.record(|| {
            let undo: Undo<'s, F> = Box::new(move |frame: &mut F| {
                undo(T::of_mut(frame).expect("a frame of its kind"));
            });
            (at, undo)
        });
        answer
    }

    /// Changes the innermost frame of the kind `T`, where one is in work
    /// (`change`).
    pub fn change_last<T: Framed<'s, F>, R>(
        &mut self,
        change: impl FnOnce(&mut T) -> (R, Box<dyn FnOnce(&mut T) + 's>),
    ) -> Option<R> {
        let at = self.innermost[T::KIND]?;
        Some(self.change(at, change))
    }

    /// Marks where the context stands as an attempt begins. O(1).
    pub fn mark(&mut self) -> Mark {
        self.floors.push(self.frames.len());
        Mark {
            trail: self.trail.mark(),
        }
    }

    /// Keeps what was changed since the mark.
    pub fn keep(&mut self, mark: Mark) {
        self.floors.pop();
        self.trail.commit(mark.trail);
    }

    /// Takes back what was changed since the mark: the frames pushed
    /// since and left, then each change in place, last first.
    pub fn back(&mut self, mark: Mark) {
        let floor = self.floors.pop().expect("an attempt is open");
        while self.frames.len() > floor {
            let entry = self.frames.pop().expect("a frame past the floor");
            self.innermost[entry.frame.kind()] = entry.hidden;
        }
        let frames = &mut self.frames;
        self.trail.back(mark.trail, |(at, undo)| {
            if let Some(entry) = frames.get_mut(at) {
                undo(&mut entry.frame);
            }
        });
    }

    /// The innermost frame of the kind `T`, with its place.
    pub fn innermost<T: Framed<'s, F>>(&self) -> Option<(usize, &T)> {
        let at = self.innermost[T::KIND]?;
        Some((at, self.get(at)))
    }

    pub fn last<T: Framed<'s, F>>(&self) -> Option<&T> {
        self.innermost().map(|(_, frame)| frame)
    }

    /// Whether a frame of the kind `T` is in work.
    pub fn any<T: Framed<'s, F>>(&self) -> bool {
        self.innermost[T::KIND].is_some()
    }

    /// The places of the frames of the kind `T`, innermost first.
    fn places<T: Framed<'s, F>>(&self) -> impl Iterator<Item = usize> + '_ {
        std::iter::successors(self.innermost[T::KIND], |&at| self.frames[at].hidden)
    }

    /// The frames of the kind `T`, innermost first, with their places.
    pub fn iter<T: Framed<'s, F>>(&self) -> impl Iterator<Item = (usize, &T)> + '_ {
        self.places::<T>().map(|at| (at, self.get(at)))
    }
}

//! The copies a program makes (`language/values.md`, Keys;
//! `language/compilation.md`, Layout, Instances, Declared functions).
//!
//! **A copy** is a definition that runs and the value forms of its
//! instance binders: its keys, its `Type` binders and its binders of a
//! family of types. Two copies are one where the member is one and each
//! value converts, up to the variables of the program the values mention
//! (`language/compilation.md`, Instances): such values are keyed by one
//! term over a binder for each variable, and the copy is walked at the
//! variables of its first demand. A key is read as a structure: Zig keys
//! an instance by its generic owner and its interned comptime arguments (`InternPool`,
//! `getFuncInstance`), rustc by a definition and its generic arguments
//! (`rustc_monomorphize/src/collector.rs`, `MonoItem`).
//!
//! **The walk.** A copy is read off the body of its member through the
//! member's reading, as evaluation reads it, so any check walks any
//! copy: its environment gives each instance binder its value, and every
//! other binder a new variable of its type there. Only the parts that run
//! are walked: no type, no body of a function that does not run, and no
//! part the count's rule of a position erases at the copy
//! (`CompiledForRules::held_where_given`), the one rule of whether a part
//! is code, which the count reads for the generic body. A part stands
//! where it is given: a value bound to a name, an argument, a field of a
//! value built; each is asked there, at the copy's values, since a class
//! changes with the instance. The class of a binder says only whether it
//! has a layout. At each node it asks what a copy owes and nothing else:
//!
//! - a `constant` statement, and the argument of a key or of a `Type`
//!   binder at a call, computes to a value form (`constant.rs`,
//!   `stuck_at`), and so does a call of a function the checker runs.
//!   Which arguments those are is the rule of the call's reading
//!   (`computed_argument`), and a parameter of a constructor's former is
//!   none: it comes from the type, given where nothing runs;
//! - a binder that runs, held `linear` or `free` at the copy, and the
//!   result of the copy where it is held so, has a layout (`layout.rs`);
//! - a call of a declared function: no binder in the program as declared
//!   is erased there, and its prototype with its `Type` arguments and
//!   keys known is read (`crossing.rs`), for the run to judge whether it
//!   is a C function and what of it does not cross;
//! - a case of several arms on a binder the copy erases cannot run;
//! - a case on a value the copy knows takes only its constructor's arm:
//!   a `match` on a key is decided in each copy. The value is read with
//!   no definition opened: one that only running the program would give
//!   is not known there, and every arm of its case is code;
//! - a call of a definition with instance binders, whose instance
//!   arguments are value forms there, is a copy demanded in turn.
//!
//! The copies are walked from a work list, each once, so a copy reached
//! on many paths costs one walk. No walk meets a cycle that grows: every
//! cycle of the block in work was checked first (LUS6004, ECMA-335
//! II.9.2's finite closure), and each block below was admitted. What
//! stops a copy is said at the call that demanded the first copy of the
//! chain, in the definition being checked, with the copy where it
//! stopped: rustc notes "the above error was encountered while
//! instantiating" at the use that chose the arguments.
//!
//! The walk of a build starts at its roots once every block they read
//! stood, in a check of its own (`build.rs`), and writes each copy it
//! walks, in the same loop: each part carries the node it fills
//! (`writing.rs`). Each slot keeps its
//! type, and once the body is written the layout of each, and of the
//! result, is written once by its shape in the layouts of the build,
//! laid out as `has_layout` lays it out at the copy.
//!
//! What a type needs is read off what is written, never inferred: a
//! binder's type is on its binder, a field's is its constructor's
//! telescope at the type of what is taken apart, and a callee's is its
//! declared type or that of the variable it is.
//!
//! Time: for each copy, its body once, beside what evaluation, `layout`
//! and the computed parts cost; each copy demanded is compared with the
//! copies of its member so far. Space: the copies and their values, and
//! one entry of the work list for each part waiting to be walked.

mod build;
mod cases;
mod cycles;
mod demand;
mod fields;
mod primitives;
mod walk;
mod writing;

pub use build::{BuildStopped, BuildWalked, Root};
pub use cycles::Cycles;

use crate::admission::check::Check;
use crate::value::{Environment, RigidNode, Value};
use luminus_copies::Prototype;
use luminus_rules_block_in_work::run::CopyStopped;
use luminus_rules_block_in_work::run::Spot;
use luminus_rules_block_in_work::run::Wrong;
use luminus_rules_conversion::class::Held;
use luminus_rules_use_count::faults::StuckAt;
use luminus_rules_use_count::layer::HoldsCounting;
use luminus_rules_use_count::replay::compiled::Copy;
use luminus_rules_use_count::rules_only::CompiledForRules;
use luminus_structures::Id;
use luminus_terms::{Class, Term};

/// What stops a copy.
#[derive(Clone, Copy, Debug)]
pub enum CopyFails {
    /// A part the checker computes is stuck at the copy (LUS2029).
    Stuck(StuckAt),
    /// A binder that runs has a type with no layout at the copy, or a
    /// declared function a binder whose layout is stuck (LUS6002).
    NoLayout(Value),
    /// The copy erases a binder that a declared function takes in the
    /// program, or that a `match` of several arms looks at (LUS6008).
    Erases,
}

impl CopyFails {
    /// What stopped the copy, with no value of the check.
    #[must_use]
    pub fn stopped(&self) -> CopyStopped {
        match self {
            Self::Stuck(_) => CopyStopped::Stuck,
            Self::NoLayout(_) => CopyStopped::NoLayout,
            Self::Erases => CopyStopped::Erases,
        }
    }
}

/// A declared function a copy calls, and how it crosses there: its C
/// type, none where the layout of a part stays stuck. Whether it is a C
/// function or an instruction of the backend's table, and so what does
/// not cross, is the run's to say (`luminus_checker_report`, `copies.rs`).
#[derive(Clone, Debug)]
pub struct Crossed {
    /// The block of the declared function, none for the block in work.
    pub block: Option<std::sync::Arc<luminus_terms::Block>>,
    pub member: luminus_terms::Member,
    pub prototype: Option<Prototype>,
}

/// What walking a copy and the copies it demands found: the first that
/// stopped, with what stopped it and the member of that copy; and each
/// declared function they call, as it crosses.
#[derive(Clone, Debug)]
struct Copied {
    stopped: Option<(CopyFails, luminus_terms::Member)>,
    crossed: Vec<Crossed>,
}

/// What stopped a copy demanded: what, the member whose body demanded
/// it, and the place of the call.
type Stopped = (CopyFails, Option<luminus_terms::Member>, Spot);

/// What the copies a block demanded gave: each that stopped, and each
/// declared function they call, as it crosses.
#[derive(Clone)]
pub struct CopiesWalked {
    pub stopped: Vec<Stopped>,
    /// Each declared function a copy calls, with the place of the call
    /// that demanded the first copy of its chain.
    pub crossed: Vec<(Crossed, Spot)>,
}

/// The copies a check walked, each once, with what stopped it.
#[derive(Debug, Default)]
struct Copies {
    walked: Vec<(Copy, Option<Term>, Option<CopyFails>)>,
}

/// A part of a body to walk where it runs, in its environment, where it
/// stands, and the node a build writes it at: none where nothing reads
/// it, as in a check that is no build.
#[derive(Clone, Copy)]
struct Part {
    term: Term,
    environment: Environment,
    stands: Stands,
    fills: Option<luminus_structures::Id<luminus_copies::Node>>,
}

/// Where a part stands, as the count's position says it: the type a
/// value given there has, where the walk knows it, and how a value given
/// there is held, which the fields of a value built there are held
/// inside.
#[derive(Clone, Copy)]
struct Stands {
    type_: Option<Value>,
    held: Held,
}

impl Stands {
    /// Where nothing says how a value given is held: alone, as the
    /// count's position of no type holds it.
    const UNTYPED: Self = Self {
        type_: None,
        held: Held::Linear,
    };
}

/// A statement of a sequence, as much of it as the walk reads.
#[derive(Clone, Copy)]
enum Statement {
    Bind {
        type_: Term,
        mark: Option<Class>,
        constant: bool,
        value: Term,
    },
    Open {
        value: Term,
        names: u32,
    },
    /// A case, with its rest's constructor, how many names that binds,
    /// and how many of them are hypotheses.
    Case {
        scrutinee: Term,
        rest: (luminus_terms::ConstructorNumber, u32, u32),
    },

    Join {
        type_: Term,
        value: Term,
        rest: Option<u32>,
    },
}

/// The branches of each case, in order.
type OtherArms = Vec<(
    Vec<(luminus_terms::ConstructorNumber, luminus_terms::Branch)>,
    Option<luminus_terms::Branch>,
)>;

/// A sequence, read off its term.
struct Sequence<'a> {
    statements: &'a [Statement],
    others: &'a OtherArms,
    slots: u32,
    result: Term,
}

/// How the walk of a case goes on: past it, with how many names it gave
/// the sequence, or not, with what it found.
/// A build has the statement the case writes where the sequence goes
/// on, and where it ends, the node of its value.
enum CaseWalked {
    Past(u32, Option<writing::Written>),
    Ends(Option<CopyFails>, Option<Id<luminus_copies::Node>>),
}

impl<'s> Check<'s> {
    /// Whether a type has a layout at the copy: what stops it where it
    /// has none.
    fn laid_out(
        &mut self,
        layout: Option<RigidNode>,
        type_: Value,
    ) -> Result<Option<CopyFails>, Wrong> {
        let Some(call) = layout else {
            return Ok(None);
        };
        Ok(match self.counting().has_layout(call, type_)? {
            true => None,
            false => Some(CopyFails::NoLayout(type_)),
        })
    }
}

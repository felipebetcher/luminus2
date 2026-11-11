//! The rules of the language, once, and the check of a finished definition.

mod action;
mod admit;
mod check;
mod class;
mod convert;
mod count;
mod evaluate;
mod level;
mod record;
mod run;
mod shape;
mod typing;
mod value;

pub use action::{Ran, Reason, Verdict};
pub use admit::{Admitted, Kernel, Refused};
pub use check::Check;
pub use class::{Answer, Held, TypeClass};
pub use count::{Fault, FaultKind, Faults, Later, Raised, Standing, Subject};
pub use level::{Found, Level};
pub use record::{RecordError, record_levels};
pub use run::{Conversion, Limits, Part, Refusal, Run, Wrong};
pub use shape::{
    Asked, BinderShape, Body, BodyShape, DefaultShape, Differs, EliminationShape, HeadShape,
    Mentioned, NeutralShape, SequenceReader, Shape, Shaped, Sign, StatementShape,
};
pub use typing::{Binding, Fields, Parameter, Sequence, Telescope};
pub use value::{
    Arguments, Checkpoint, Closure, Environment, Flexible, Instance, Local, Neutral, Region, Rigid,
    Suspended, Tuple, Value,
};

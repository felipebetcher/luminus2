//! The rules of the language, once, and the check of a finished definition.

mod admit;
mod check;
mod convert;
mod evaluate;
mod run;
mod shape;
mod typing;
mod value;

pub use admit::{Admitted, Kernel, Refused};
pub use check::Check;
pub use run::{Conversion, Limits, Part, Refusal, Run, Wrong};
pub use shape::{
    BinderShape, Body, BodyShape, DefaultShape, EliminationShape, HeadShape, Mentioned,
    NeutralShape, SequenceReader, Shape, Shaped, StatementShape,
};
pub use typing::{Fields, Sequence, Telescope};
pub use value::{
    Arguments, Checkpoint, Closure, Environment, Flexible, Instance, Local, Neutral, Region, Rigid,
    Suspended, Tuple, Value,
};

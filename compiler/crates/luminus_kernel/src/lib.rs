//! The rules of the language, once, and the check of a finished definition.

mod admit;
mod check;
mod convert;
mod evaluate;
mod run;
mod typing;
mod value;

pub use admit::{Admitted, Kernel, Refused};
pub use check::Check;
pub use run::{Conversion, Limits, Refusal, Run, Wrong};
pub use typing::Telescope;
pub use value::{
    Checkpoint, Closure, Environment, Local, Neutral, Region, Rigid, Suspended, Value,
};

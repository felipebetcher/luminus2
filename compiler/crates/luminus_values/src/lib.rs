//! Values and their evaluation: what can be said of a term without a
//! rule of typing.

pub mod answers;
pub mod collect;
pub mod enumerations;
pub mod evaluate;
pub mod floats;
pub mod holds;
pub mod levels;
pub mod limits;
pub mod numbers;
pub mod reads;
pub mod shape;
pub mod value;

/// SPIKE: counts of the experiment: constructed made, constructed with
/// parameters, parameters copied by constructor_form, by of_constructor,
/// by the writer, rigid nodes made.
pub static SPIKE: [std::sync::atomic::AtomicU64; 6] =
    [const { std::sync::atomic::AtomicU64::new(0) }; 6];
/// SPIKE: adds to a count.
pub fn spike(at: usize, by: u64) {
    SPIKE[at].fetch_add(by, std::sync::atomic::Ordering::Relaxed);
}

//! What a walk sets for its own extent and puts back after. One bracket
//! (`with`) runs the walk between the put and the put back of a
//! `Setting`, so the saving, the putting back on every path the walk
//! answers by (a `?` inside it among them) and the order under nesting
//! are written once, for the rules and the checker alike. A setting is
//! a field of a layer (`field_setting!`), or a place in the state whose
//! put moves more than a field, as the refinement in force
//! (`luminus_rules_conversion`, `layer.rs`, `Refined`) or where the checker's
//! walk stands (`luminus_checker_state`, `checker.rs`, `Surroundings`).
//! Several set together are one setting as a tuple, put in order and
//! put back the last first; one that a walk may leave as it is, is an
//! `Option`.
//!
//! **Only the bracket sets.** `put` and `put_back` take a `Bracket`,
//! which only this module makes, so no code outside `with` calls them:
//! nothing set for a walk is left set after it, and nothing put back
//! was not put.
//!
//! **What comes back is what was there.** `put` gives what stood before
//! the walk, and `put_back` puts that, not a value made again from it:
//! a count raised for a walk is put back to the count that stood, not
//! lowered by one. Most settings replace what stood; one changed by the
//! walk itself, as the refinements a walk puts in force or the names a
//! block's statements bind, puts nothing and only puts back
//! (`Refined::ByTheWalk`; `luminus_checker_state`, `NamesOfBlock`). What
//! the walk left in a setting, which a caller may read, the walk reads
//! as its last step, before the put back.
//!
//! This is the one function of rustc's dependency graph that sets the
//! task of the implicit context for the extent of a closure
//! (`rustc_middle`, `dep_graph`, `with_deps`), behind which each
//! `with_ignore`, `with_task` is a value passed; the context there is
//! put back by a guard, here by the bracket, since a walk answers by a
//! value and never unwinds.
//!
//! Cost: O(1) beside the walk and what each put and put back does.

/// What lets a setting be put and put back: only `with` makes one.
pub struct Bracket(());

/// Something a walk sets for its own extent, in the layer `L`: `put`
/// sets it, or leaves it to the walk, and gives what was there before,
/// which `put_back` puts back.
pub trait Setting<L> {
    /// What was there before the walk.
    type Before;

    fn put(self, layer: &mut L, bracket: Bracket) -> Self::Before;

    fn put_back(before: Self::Before, layer: &mut L, bracket: Bracket);
}

/// Runs `walk` with `setting` put, and puts back what was there before
/// once `walk` answers, whatever it answers.
pub fn with<L, S: Setting<L>, T>(layer: &mut L, setting: S, walk: impl FnOnce(&mut L) -> T) -> T {
    let before = setting.put(layer, Bracket(()));
    let answer = walk(layer);
    S::put_back(before, layer, Bracket(()));
    answer
}

/// A setting a walk may leave as it is: none sets nothing.
impl<L, S: Setting<L>> Setting<L> for Option<S> {
    type Before = Option<S::Before>;

    fn put(self, layer: &mut L, _: Bracket) -> Self::Before {
        self.map(|setting| setting.put(layer, Bracket(())))
    }

    fn put_back(before: Self::Before, layer: &mut L, _: Bracket) {
        if let Some(before) = before {
            S::put_back(before, layer, Bracket(()));
        }
    }
}

/// Several settings as one, put in their order and put back the last
/// first.
macro_rules! tuple_setting {
    ($($setting:ident $before:ident),+; $($reversed:ident $reversed_before:ident),+) => {
        impl<L, $($setting: Setting<L>),+> Setting<L> for ($($setting,)+) {
            type Before = ($($setting::Before,)+);

            fn put(self, layer: &mut L, _: Bracket) -> Self::Before {
                let ($($before,)+) = self;
                ($($before.put(layer, Bracket(())),)+)
            }

            fn put_back(($($before,)+): Self::Before, layer: &mut L, _: Bracket) {
                $($reversed::put_back($reversed_before, layer, Bracket(()));)+
            }
        }
    };
}

tuple_setting!(A a, B b; B b, A a);
tuple_setting!(A a, B b, C c; C c, B b, A a);
tuple_setting!(A a, B b, C c, D d; D d, C c, B b, A a);

/// A setting that is a field of a layer: `field_setting!(doc, visibility
/// Name<'a>(Value) for [generics] Layer, |layer| &mut place)`. The field
/// is replaced by the value the setting holds, and what it held is put
/// back.
#[macro_export]
macro_rules! field_setting {
    (
        $(#[$meta:meta])*
        $visibility:vis $name:ident$(<$lifetime:lifetime>)?($value:ty)
        for [$($generics:tt)*] $layer:ty,
        |$reached:ident| $place:expr
    ) => {
        $(#[$meta])*
        $visibility struct $name$(<$lifetime>)?(pub $value);

        impl<$($generics)*> $crate::setting::Setting<$layer> for $name$(<$lifetime>)? {
            type Before = $value;

            fn put(self, $reached: &mut $layer, _: $crate::setting::Bracket) -> $value {
                std::mem::replace($place, self.0)
            }

            fn put_back(before: $value, $reached: &mut $layer, _: $crate::setting::Bracket) {
                *$place = before;
            }
        }
    };
}

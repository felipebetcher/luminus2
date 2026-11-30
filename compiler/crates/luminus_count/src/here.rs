//! Where the walk stands: the one answer to what a position is
//! (`language/theory.md`, Classes, Counting; Rules 1, 5 and 6).
//!
//! A rule enters the position of each part before it asks for it, and
//! leaves it after (`log.rs`): that is the one place a position is made.
//! What a position is, everyone reads off `Here`, which `Positions::here`
//! alone makes, and none reads the state below it: its fields are private
//! to this module.
//!
//! **The questions.** A position answers several questions, each its own
//! field or method, and no answer stands for another:
//!
//! - whether anything is counted here (`erased`): not inside a type, an
//!   argument for a binder held `ghost`, the value of a binding written
//!   `ghost` or the body of an erased function. There a local is its value
//!   (rule 1), and nothing is logged;
//! - whether a type stands around (`in_type`): a mention there captures
//!   nothing (`language/syntax.md`, What no lambda captures);
//! - how a value given here is held (`standing`): to a binder of a type
//!   and a mark, as the result of a function, to a name whose type is
//!   found from the value, or computed by the checker;
//! - what code stands here (`kind`, `nothing_runs`, `compiled`): code that
//!   runs, the body of a tracked function, which emits nothing and counts
//!   its tokens, or the body of a function the checker runs;
//! - what the checker computes around it (`computes`): a key, a constant,
//!   or the value of a definition at the top level, where nothing runs and
//!   a call that is no term never stands (`new_value_stands`);
//! - whether the walk reads a term written back (`read_back`), which is no
//!   position of the program.
//!
//! "Counts nothing" is no answer of its own: a name held `ghost` by the
//! class of its type alone is counted (`standing` says how it holds what
//! flows in), and a call there runs.
//!
//! This is how Idris 2 elaborates (`TTImp.Elab.Check`): the multiplicity
//! of the position, `RigCount`, is an argument of `check`, an argument's
//! is the product of the call's and of its binder's (`rig |*| rigb`,
//! `TTImp.Elab.App`), and whether the walk is in a type is a separate
//! mode (`ElabMode`, `InType`). Agda keeps the same two apart in its
//! environment, `envModality` and `envWorkingOnTypes` (`workOnTypes`).
//! In both a metavariable records the position it was made in
//! (`metaVar fc argRig`, `getMetaModality`), and its solution is judged
//! against it: here the rule of an unknown judges a value found where
//! the program asks one (`log.rs`, `Obligation::Found`). Atkey's
//! Quantitative Type Theory (LICS 2018) states it as the judgment's own
//! resource, with types formed at 0.
//!
//! Time: O(1) for every question but `computes`, which reads the
//! positions entered since the function around (O(those)). Space: one
//! entry for each position entered and not erased, as deep as the walk.

use luminus_terms::Kind;

use crate::log::Computes;
use crate::value::Value;
use luminus_conversion::class::Held;
use luminus_terms::{Class, Kinded, Unknown};

/// How a value given at a position that is counted is held.
#[derive(Clone, Copy, Debug)]
pub enum Standing {
    /// Given to a binder, a field or a name of this type and mark,
    /// inside a value held at `inside`: a part a value is built of is
    /// held as the value holds it (`language/theory.md`, The class), and
    /// any other is held alone, at `Linear`.
    Held {
        type_: Value,
        mark: Option<Class>,
        inside: Held,
    },
    /// The result of a function, of this type.
    Result { type_: Value },
    /// Given to a name whose type is found from the value, so that
    /// nothing says yet how it is held.
    Untyped,
    /// Computed by the checker, of this type: the argument of a key, the
    /// value of a constant, or that of a definition at the top level,
    /// which is not computed where its type is `ghost` (`computes`).
    Constant { type_: Value, computes: Computes },
}

/// What a position is. Only `Positions::here` makes one.
#[derive(Clone, Copy, Debug)]
pub struct Here {
    /// What is counted here; none where nothing is.
    counted: Option<Counted>,
    /// Whether a type stands around.
    in_type: bool,
    /// Whether the walk reads a term written back.
    read_back: bool,
}

/// What a position that is counted is.
#[derive(Clone, Copy, Debug)]
struct Counted {
    /// How a value given here is held; none outside every position, where
    /// it is held as `Untyped` says.
    standing: Option<Standing>,
    /// Inside the body of a tracked function.
    in_tracked: bool,
    /// Inside the body of a function the checker runs.
    in_checked: bool,
    /// What the checker computes of the part around, the nearest before
    /// the body of a function.
    computes: Option<Computes>,
}

impl Here {
    /// Whether nothing is counted here: a type, an argument for a binder
    /// held `ghost`, the value of a binding written `ghost`, the body of
    /// an erased function. Nothing runs here either.
    #[must_use]
    pub fn erased(&self) -> bool {
        self.counted.is_none()
    }

    /// Whether a type stands around: a mention here is no capture.
    #[must_use]
    pub fn in_type(&self) -> bool {
        self.in_type
    }

    /// Whether the walk reads a term written back: it logs mentions, and
    /// is no position of the program a call leans on a member at.
    #[must_use]
    pub fn read_back(&self) -> bool {
        self.read_back
    }

    /// How a value given here is held, where something is counted.
    #[must_use]
    pub fn standing(&self) -> Option<Standing> {
        self.counted
            .map(|counted| counted.standing.unwrap_or(Standing::Untyped))
    }

    /// The kind of the code here: erased where nothing is counted,
    /// tracked in the body of a tracked function, which emits no code,
    /// and otherwise code that runs (`language/theory.md`, Three kinds of
    /// function). A join point is of this kind.
    #[must_use]
    pub fn kind(&self) -> Kind {
        match self.counted {
            None => Kind::Erased,
            Some(Counted {
                in_tracked: true, ..
            }) => Kind::Tracked,
            Some(_) => Kind::Runs,
        }
    }

    /// Whether nothing here runs: erased, or in the body of a tracked
    /// function (rule 6 of `language/theory.md`, Rules): a mention gives
    /// no reason to be an action, and what may not end is refused.
    #[must_use]
    pub fn nothing_runs(&self) -> bool {
        self.kind() != Kind::Runs
    }

    /// Whether a call here is compiled where it stands: counted, and in
    /// no tracked function and no function the checker runs.
    #[must_use]
    pub fn compiled(&self) -> bool {
        self.counted
            .is_some_and(|counted| !counted.in_tracked && !counted.in_checked)
    }

    /// Whether a value the checker computed leaves its memory here: it is
    /// counted, and in no function the checker runs.
    #[must_use]
    pub fn leaves_the_checker(&self) -> bool {
        self.counted.is_some_and(|counted| !counted.in_checked)
    }

    /// What the checker computes of the part around, where one stands
    /// before the body of a function.
    #[must_use]
    pub fn computes(&self) -> Option<Computes> {
        self.counted.and_then(|counted| counted.computes)
    }

    /// Whether what is here is part of what the checker computes: a key,
    /// a constant, a value at the top level not erased.
    #[must_use]
    pub fn computed(&self) -> bool {
        self.computes()
            .is_some_and(|computes| computes != Computes::Never)
    }

    /// Whether code of a function stands here, code that runs or is
    /// tracked: something is counted, and no part the checker computes,
    /// or erases at the top level, stands around before the body of a
    /// function. Where it does not, `constant` changes nothing, and a
    /// part the checker would bind in front stands in place.
    #[must_use]
    pub fn in_code(&self) -> bool {
        !self.erased() && self.computes().is_none()
    }

    /// Whether a call that is no term may stand here (rule 6 of
    /// `language/theory.md`, Rules): where something is counted, but in
    /// the value of a definition at the top level, where nothing runs.
    #[must_use]
    pub fn new_value_stands(&self) -> bool {
        !self.erased() && !self.computes().is_some_and(Computes::at_the_top_level)
    }
}

/// The positions entered around what the walk stands at. Its fields are
/// read by `here` alone, and changed by the methods below as a rule
/// enters a position and leaves it.
#[derive(Clone, Debug, Default)]
pub(crate) struct Positions {
    /// How many positions where nothing is counted stand around.
    erased: u32,
    /// How many erased positions stood where the outermost type position
    /// around was entered; none outside one. A lambda opens with none,
    /// but one that stands in a type, which is in that type position
    /// whole.
    types: Option<u32>,
    /// How many tracked functions stand around.
    tracked: u32,
    /// How many bodies of functions the checker runs stand around.
    checked: u32,
    /// How many reads of a term written back stand around.
    read_back: u32,
    /// The positions entered where something is counted, innermost last,
    /// each with its serial, which the stamp of a typed term reads.
    flows: Vec<(Standing, u32)>,
    /// How many such positions were entered: the serial of the next.
    serials: u32,
}

/// What a walk taken up later stands in (`log.rs`, `CountStood`).
#[derive(Clone, Copy, Debug)]
pub(crate) struct Stood {
    erased: u32,
    types: Option<u32>,
    tracked: u32,
    checked: u32,
    flow: Option<(Standing, u32)>,
}

/// Where a lambda opened: the type position around it.
#[derive(Clone, Copy, Debug)]
pub(crate) struct LambdaTypes(Option<u32>);

impl Positions {
    /// What the position the walk stands at is. O(the positions entered
    /// since the function around).
    pub(crate) fn here(&self) -> Here {
        let counted = (self.erased == 0).then(|| Counted {
            standing: self.flows.last().map(|(standing, _)| *standing),
            in_tracked: self.tracked > 0,
            in_checked: self.checked > 0,
            computes: self.computes(),
        });
        Here {
            counted,
            in_type: self.types.is_some(),
            read_back: self.read_back > 0,
        }
    }

    /// What the nearest constant standing around computes, before the
    /// body of a function.
    fn computes(&self) -> Option<Computes> {
        for (standing, _) in self.flows.iter().rev() {
            match standing {
                Standing::Constant { computes, .. } => return Some(*computes),
                Standing::Result { .. } => return None,
                Standing::Held { .. } | Standing::Untyped => {}
            }
        }
        None
    }

    /// Whether something is counted here: whether an event is logged.
    pub(crate) fn counted(&self) -> bool {
        self.erased == 0
    }

    /// Whether the walk stands in the body of a tracked function.
    pub(crate) fn in_tracked(&self) -> bool {
        self.tracked > 0
    }

    /// The innermost position entered where something is counted.
    pub(crate) fn innermost(&self) -> Option<Standing> {
        self.flows.last().map(|(standing, _)| *standing)
    }

    /// The serial of the innermost position entered where something is
    /// counted; zero where none is.
    pub(crate) fn serial(&self) -> u32 {
        self.flows.last().map_or(0, |(_, serial)| *serial)
    }

    /// How many positions were entered so far.
    pub(crate) fn serials(&self) -> u32 {
        self.serials
    }

    /// How deep the walk stands: the positions counted and the erased
    /// ones around it, which a part is the whole of where they are as
    /// they were where it began.
    pub(crate) fn depth(&self) -> (usize, u32) {
        (self.flows.len(), self.erased)
    }

    /// How many erased positions stand around.
    pub(crate) fn erased_depth(&self) -> u32 {
        self.erased
    }

    /// Whether a part walked now, where nothing is counted, stands in no
    /// type opened since the erased depth `depth`.
    pub(crate) fn in_no_type_since(&self, depth: u32) -> bool {
        depth > 0 && self.types.is_none_or(|types| types <= depth)
    }

    /// Enters a position where nothing is counted.
    pub(crate) fn enter_erased(&mut self) {
        self.erased += 1;
    }

    /// Enters an erased position that is a type.
    pub(crate) fn enter_type(&mut self) {
        self.erased += 1;
        self.types.get_or_insert(self.erased);
    }

    /// Enters a position where something is counted. Its serial.
    pub(crate) fn enter(&mut self, standing: Standing) -> u32 {
        self.serials += 1;
        self.flows.push((standing, self.serials));
        self.serials
    }

    /// Leaves the position entered last: whether something was counted
    /// in it.
    pub(crate) fn leave(&mut self) -> bool {
        if self.erased > 0 {
            if self.types == Some(self.erased) {
                self.types = None;
            }
            self.erased -= 1;
            false
        } else {
            self.flows.pop();
            true
        }
    }

    /// Leaves a position entered where something was counted, as the
    /// value of a name whose type is found from the value.
    pub(crate) fn leave_counted(&mut self) {
        self.flows.pop();
    }

    /// A term written back is read, or its reading ended.
    pub(crate) fn reading_back(&mut self, begins: bool) {
        match begins {
            true => self.read_back += 1,
            false => self.read_back -= 1,
        }
    }

    /// A function of this kind begins: a tracked one, or one whose kind
    /// is not found yet, is counted wherever it stands, so the erased
    /// positions around are set aside, and given back to `function_ends`.
    pub(crate) fn function_begins(&mut self, kind: Kinded<Unknown>) -> u32 {
        let erased = match kind {
            Kinded::Is(Kind::Tracked) | Kinded::Waits(_) => std::mem::take(&mut self.erased),
            Kinded::Is(_) => 0,
        };
        match kind {
            Kinded::Is(Kind::Tracked) => self.tracked += 1,
            Kinded::Is(Kind::Checked) => self.checked += 1,
            Kinded::Is(_) | Kinded::Waits(_) => {}
        }
        erased
    }

    /// A function of this kind ended, with the erased positions its
    /// beginning set aside.
    pub(crate) fn function_ends(&mut self, kind: Kinded<Unknown>, erased: u32) {
        match kind {
            Kinded::Is(Kind::Tracked) => self.tracked -= 1,
            Kinded::Is(Kind::Checked) => self.checked -= 1,
            Kinded::Is(_) | Kinded::Waits(_) => {}
        }
        self.erased += erased;
    }

    /// The type position a lambda opens in.
    pub(crate) fn lambda_opens(&self) -> LambdaTypes {
        LambdaTypes(self.types)
    }

    /// A lambda ended: the type position around is the one it opened in.
    pub(crate) fn lambda_ends(&mut self, opened: LambdaTypes) {
        self.types = opened.0;
    }

    /// Where a walk taken up later stands.
    pub(crate) fn stood(&self) -> Stood {
        Stood {
            erased: self.erased,
            types: self.types,
            tracked: self.tracked,
            checked: self.checked,
            flow: self.flows.last().copied(),
        }
    }

    /// Stands where a walk taken up later stood; what stood here before,
    /// to stand in again (`resumed`).
    pub(crate) fn resume(&mut self, stood: &Stood) -> Self {
        // The walk stands in one position, the one it stood in, or one
        // where nothing says yet how a value is held.
        let flows = vec![stood.flow.unwrap_or((Standing::Untyped, 0))];
        Self {
            erased: std::mem::replace(&mut self.erased, stood.erased),
            types: std::mem::replace(&mut self.types, stood.types),
            tracked: std::mem::replace(&mut self.tracked, stood.tracked),
            checked: std::mem::replace(&mut self.checked, stood.checked),
            read_back: self.read_back,
            flows: std::mem::replace(&mut self.flows, flows),
            serials: self.serials,
        }
    }

    /// Stands again where the walk stood before a walk taken up later.
    pub(crate) fn resumed(&mut self, before: Self) {
        let serials = self.serials;
        *self = Self { serials, ..before };
    }

    /// No position stands around: the walk of a member starts again,
    /// or the member is given up.
    pub(crate) fn restart(&mut self) {
        let serials = self.serials;
        let read_back = self.read_back;
        *self = Self {
            serials,
            read_back,
            checked: self.checked,
            ..Self::default()
        };
    }
}

impl Computes {
    /// Whether the part computed is the value of a definition at the top
    /// level, or the content of a cell of static memory, where nothing
    /// runs.
    #[must_use]
    pub fn at_the_top_level(self) -> bool {
        !matches!(self, Computes::Always)
    }
}

//! Where the walk stands: the one answer to what a position is
//! (`language/theory.md`, Classes, Counting; Rules 1, 5 and 6).
//!
//! A rule enters the position of each part before it asks for it, and
//! leaves it after (`log.rs`): that is the one place a position is made.
//! What a position is, everyone reads off `Here`, which `Positions::here`
//! alone makes, and none reads the state below it: its fields are private
//! to this module.
//!
//! **The walk and the replay.** The log records each position a rule
//! entered, with what it was entered at, and the replay makes the same
//! calls of `Positions` from it (`replay.rs`, `Paths`), so the count's
//! verdicts read a position as the walk did. What a position is may wait
//! on a class or a kind not known while the walk stands there: the walk
//! reads it with what is known, and the replay, which runs once every
//! unknown so far is solved, reads it again from what it depended on
//! (`log/counting.rs`, `held_standing`, `computes_of`). A subject a rule looks at, a
//! callee, a scrutinee, a value a field is read of, is no position: what
//! stands in it stands in the position around. The walk does not know
//! where a subject ends, since a driver may ask one no rule takes: a part
//! built inside one is held at the walk as the value around holds it, and
//! at the replay alone (`replay.rs`, `enter_held_at`).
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
//! - what code stands here (`kind`, `nothing_runs`, `compiled`,
//!   `compiled_code`): code that runs, the body of a tracked function or
//!   of one inside it, which emits nothing and counts its tokens, or the
//!   body of a function the checker runs, whose own lambdas are code
//!   where the value it computes holds them; and the part the checker
//!   computes a function around is written in (`beside`), whose body is
//!   code only where the type of that part holds a code address, which
//!   the replay owes there (`replay/compiled.rs`) and a reader that
//!   decides at once asks of the count (`Check::code_runs_here`);
//! - what the checker computes around it (`computes`, `computed`,
//!   `uses_counted`): a key, a constant, or the value of a definition at
//!   the top level, its type written or found from it, which is where only
//!   terms stand (`new_value_stands`);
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
//! entry for each position entered and not erased and one for each
//! function around, as deep as the walk.

use luminus_terms::Kind;

use crate::log::Computes;
use crate::value::Value;
use luminus_rules_conversion::class::Held;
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
    /// The result of a function, of this type, held inside a value held
    /// `inside`: `tracked` in the body of a tracked function.
    Result { type_: Value, inside: Held },
    /// Given to a name whose type is found from the value, so that
    /// nothing says yet how it is held.
    Untyped,
    /// Computed by the checker, of this type: the argument of a key, the
    /// value of a constant, or that of a definition at the top level,
    /// which is not computed where its type is `ghost` (`computes`). The
    /// type of the value of a definition whose type is found from it is
    /// an unknown until the value is walked, which its driver solves
    /// then (`Check::found_definition`); it is none where that value is a
    /// function written with its signature, whose type the signature
    /// gives inside the walk, and whose body is code, since it is the
    /// whole value.
    Constant {
        computes: Computes,
        type_: Option<Value>,
    },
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
    /// The type of the outermost part the checker computes that a
    /// function around stands in (`beside`).
    beside: Option<Value>,
}

impl Here {
    /// Whether nothing is counted here: a type, an argument for a binder
    /// held `ghost`, the value of a binding written `ghost`, the body of
    /// an erased function. This is erased or tracked code, and where only
    /// terms stand (`language/theory.md`, Rules, 6).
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
    pub(crate) fn read_back(&self) -> bool {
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

    /// Whether this is erased or tracked code (rule 6 of
    /// `language/theory.md`, Rules): erased, or in the body of a tracked
    /// function. A mention gives no reason to be an action, and what may
    /// not end is refused.
    #[must_use]
    pub fn nothing_runs(&self) -> bool {
        self.kind() != Kind::Runs
    }

    /// Whether a call here is compiled where it stands: counted, and in
    /// no tracked function and no function the checker runs. A reason to
    /// be an action is kept only here.
    #[must_use]
    pub(crate) fn compiled(&self) -> bool {
        self.counted
            .is_some_and(|counted| !counted.in_tracked && !counted.in_checked)
    }

    /// Whether what stands here is compiled as code: a call here is
    /// compiled, and no part the checker computes stands around. A local
    /// bound here has a layout, and a copy a call demands is made.
    #[must_use]
    pub(crate) fn compiled_code(&self) -> bool {
        self.compiled() && !self.computed()
    }

    /// The type of the outermost part the checker computes that a
    /// function around the walk is written in, as the replay reads it (`replay.rs`,
    /// `Frame::beside`): that function is run by the checker as the part
    /// is computed, and its body is code only where the type of the part
    /// holds a code address, so that the value computed may hold it
    /// (`language/values.md`, What runs). Where the function is the
    /// whole value, its type is that of the part, which holds it. Where
    /// the type is found from the value, it is an unknown while the value
    /// is walked, which a reader waits on. None where no function around
    /// stands in such a part, where it is a function written with its
    /// signature that is the whole value, and where nothing is counted.
    #[must_use]
    pub fn beside(&self) -> Option<Value> {
        self.counted.and_then(|counted| counted.beside)
    }

    /// Whether a value the checker computed leaves its memory here: it is
    /// counted, and in no function the checker runs.
    #[must_use]
    pub(crate) fn leaves_the_checker(&self) -> bool {
        self.counted.is_some_and(|counted| !counted.in_checked)
    }

    /// What the checker computes of the part around, where one stands
    /// before the body of a function.
    #[must_use]
    fn computes(&self) -> Option<Computes> {
        self.counted.and_then(|counted| counted.computes)
    }

    /// Whether what is here is part of what the checker computes: a key,
    /// a constant, a value at the top level not erased.
    #[must_use]
    pub fn computed(&self) -> bool {
        self.computes()
            .is_some_and(|computes| computes != Computes::Never)
    }

    /// Whether a use here is counted: something is counted, and the
    /// checker computes nothing around (`replay.rs`).
    #[must_use]
    pub(crate) fn uses_counted(&self) -> bool {
        !self.erased() && !self.computed()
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

    /// Whether a call that is no term may stand here: this is not where
    /// only terms stand (rule 6 of `language/theory.md`, Rules), erased or
    /// in the value of a definition at the top level or the content of a
    /// cell of static memory.
    #[must_use]
    pub fn new_value_stands(&self) -> bool {
        !self.erased() && !self.computes().is_some_and(Computes::at_the_top_level)
    }
}

/// The positions entered around where the walk, or the replay, stands.
/// Its fields are read by `here` alone, and changed by the methods below
/// as a rule enters a position and leaves it; the replay makes the same
/// calls from the events of the log (`replay.rs`, `Paths`), so a position
/// is read the same at both.
#[derive(Clone, Debug, Default)]
pub(crate) struct Positions {
    /// How many positions where nothing is counted stand around.
    erased: u32,
    /// How many erased positions stood where the outermost type position
    /// around was entered; none outside one. A lambda opens with none,
    /// but one that stands in a type, which is in that type position
    /// whole.
    types: Option<u32>,
    /// How many reads of a term written back stand around.
    read_back: u32,
    /// The positions entered where something is counted, innermost last,
    /// each with its serial, which the stamp of a typed term reads.
    flows: Vec<(Standing, u32)>,
    /// The functions around, innermost last.
    functions: Vec<Around>,
    /// How many such positions were entered: the serial of the next.
    serials: u32,
}

/// A function around the walk.
#[derive(Clone, Copy, Debug)]
struct Around {
    /// Whether it, or a function around it, is tracked.
    tracked: bool,
    /// Whether it, or a function around it, is one the checker runs.
    checked: bool,
    /// How many positions where something is counted stood where it
    /// began: what the checker computes around it is read no further.
    flows: u32,
    /// The outermost part the checker computes that it, or a function
    /// around it, stands in, by its type (`Here::beside`).
    beside: Option<Value>,
    /// The erased positions it set aside, given back where it ends.
    set_aside: u32,
}

/// What a walk taken up later stands in (`log.rs`, `CountStood`): what
/// `Here` reads of the positions around it, and no more.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Stood {
    erased: u32,
    types: Option<u32>,
    around: Option<Around>,
    /// The nearest position the checker computes, before the function
    /// around, where it is not the innermost.
    constant: Option<(Standing, u32)>,
    flow: Option<(Standing, u32)>,
}

/// How the positions stood before a change, to stand so again
/// (`Positions::before`, `restore`): each change pushes or pops at most
/// one flow and one function, at the top, so the lengths and the tops
/// say what it changed.
#[derive(Clone, Copy, Debug)]
pub(crate) struct PositionsBefore {
    erased: u32,
    types: Option<u32>,
    read_back: u32,
    serials: u32,
    flows: usize,
    flow: Option<(Standing, u32)>,
    functions: usize,
    function: Option<Around>,
}

/// A position set aside (`Positions::set_aside`).
#[derive(Clone, Copy, Debug)]
pub(crate) enum SetAside {
    /// Where nothing was counted, and whether it opened a type.
    Erased {
        type_: bool,
    },
    Counted(Option<(Standing, u32)>),
}

/// Where a lambda opened: the type position around it.
#[derive(Clone, Copy, Debug)]
pub(crate) struct LambdaTypes(Option<u32>);

impl Positions {
    /// What the position the walk stands at is. O(the positions entered
    /// since the function around).
    pub(crate) fn here(&self) -> Here {
        let around = self.functions.last();
        let counted = (self.erased == 0).then(|| Counted {
            standing: self.innermost(),
            in_tracked: around.is_some_and(|around| around.tracked),
            in_checked: around.is_some_and(|around| around.checked),
            computes: self.computes(),
            beside: around.and_then(|around| around.beside),
        });
        Here {
            counted,
            in_type: self.types.is_some(),
            read_back: self.read_back > 0,
        }
    }

    /// The positions entered since the function around.
    fn since_function(&self) -> &[(Standing, u32)] {
        let start = self
            .functions
            .last()
            .map_or(0, |around| around.flows as usize);
        self.flows.get(start..).unwrap_or_default()
    }

    /// What the nearest constant standing around computes, before the
    /// body of a function.
    fn computes(&self) -> Option<Computes> {
        match self.nearest_constant() {
            Some((Standing::Constant { computes, .. }, _)) => Some(computes),
            _ => None,
        }
    }

    /// The nearest constant standing around, before the body of a
    /// function, with its serial.
    fn nearest_constant(&self) -> Option<(Standing, u32)> {
        self.since_function()
            .iter()
            .rev()
            .find(|(standing, _)| matches!(standing, Standing::Constant { .. }))
            .copied()
    }

    /// Whether something is counted here: whether an event is logged.
    pub(crate) fn counted(&self) -> bool {
        self.erased == 0
    }

    /// Whether the walk stands in the body of a tracked function, or of
    /// a function inside one.
    pub(crate) fn in_tracked(&self) -> bool {
        self.functions.last().is_some_and(|around| around.tracked)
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

    /// How the positions stand, to stand so again after a change
    /// (`restore`). O(1).
    pub(crate) fn before(&self) -> PositionsBefore {
        PositionsBefore {
            erased: self.erased,
            types: self.types,
            read_back: self.read_back,
            serials: self.serials,
            flows: self.flows.len(),
            flow: self.flows.last().copied(),
            functions: self.functions.len(),
            function: self.functions.last().copied(),
        }
    }

    /// Stands as `before` says, after one change since. O(1).
    pub(crate) fn restore(&mut self, before: PositionsBefore) {
        self.erased = before.erased;
        self.types = before.types;
        self.read_back = before.read_back;
        self.serials = before.serials;
        self.flows.truncate(before.flows);
        if self.flows.len() < before.flows {
            self.flows.extend(before.flow);
        }
        self.functions.truncate(before.functions);
        if self.functions.len() < before.functions {
            self.functions.extend(before.function);
        }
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

    /// Leaves the position entered last, and says what it was, to be
    /// entered again (`enter_again`): a statement bound in front stands
    /// outside the positions its statement entered (`replay.rs`).
    pub(crate) fn set_aside(&mut self) -> SetAside {
        if self.erased > 0 {
            let type_ = self.types == Some(self.erased);
            self.leave();
            SetAside::Erased { type_ }
        } else {
            SetAside::Counted(self.flows.pop())
        }
    }

    /// Enters again a position set aside.
    pub(crate) fn enter_again(&mut self, aside: SetAside) {
        match aside {
            SetAside::Erased { type_: true } => self.enter_type(),
            SetAside::Erased { type_: false } => self.enter_erased(),
            SetAside::Counted(flow) => self.flows.extend(flow),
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
    /// positions around are set aside until it ends. How many were.
    pub(crate) fn function_begins(&mut self, kind: Kinded<Unknown>) -> u32 {
        let set_aside = match kind {
            Kinded::Is(Kind::Tracked) | Kinded::Waits(_) => std::mem::take(&mut self.erased),
            Kinded::Is(_) => 0,
        };
        let around = self.functions.last();
        // The outermost part the checker computes it stands in: that of
        // the function around, or the first since it began.
        let beside = around.and_then(|around| around.beside).or_else(|| {
            self.since_function()
                .iter()
                .find_map(|(standing, _)| match standing {
                    Standing::Constant { type_, .. } => Some(*type_),
                    Standing::Held { .. } | Standing::Result { .. } | Standing::Untyped => None,
                })
                .flatten()
        });
        self.functions.push(Around {
            tracked: kind == Kinded::Is(Kind::Tracked)
                || around.is_some_and(|around| around.tracked),
            checked: kind == Kinded::Is(Kind::Checked)
                || around.is_some_and(|around| around.checked),
            flows: self.flows.len() as u32,
            beside,
            set_aside,
        });
        set_aside
    }

    /// The function begun last ends: the erased positions its beginning
    /// set aside stand again.
    pub(crate) fn function_ends(&mut self) {
        if let Some(around) = self.functions.pop() {
            self.erased += around.set_aside;
        }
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
        let flow = self.flows.last().copied();
        let constant = self
            .nearest_constant()
            .filter(|&(_, serial)| flow.is_none_or(|(_, last)| last != serial));
        Stood {
            erased: self.erased,
            types: self.types,
            around: self.functions.last().copied(),
            constant,
            flow,
        }
    }

    /// Stands where a walk taken up later stood; what stood here before,
    /// to stand in again (`resumed`).
    pub(crate) fn resume(&mut self, stood: &Stood) -> Self {
        // The walk stands in the position it stood in, or one where
        // nothing says yet how a value is held, inside the constant it
        // stood in and the function around: what `here` reads.
        let mut flows: Vec<(Standing, u32)> = stood.constant.into_iter().collect();
        flows.push(stood.flow.unwrap_or((Standing::Untyped, 0)));
        let functions = stood
            .around
            .map(|around| Around {
                flows: 0,
                set_aside: 0,
                ..around
            })
            .into_iter()
            .collect();
        Self {
            erased: std::mem::replace(&mut self.erased, stood.erased),
            types: std::mem::replace(&mut self.types, stood.types),
            read_back: self.read_back,
            flows: std::mem::replace(&mut self.flows, flows),
            functions: std::mem::replace(&mut self.functions, functions),
            serials: self.serials,
        }
    }

    /// Stands again where the walk stood before a walk taken up later.
    pub(crate) fn resumed(&mut self, before: Self) {
        let serials = self.serials;
        *self = Self { serials, ..before };
    }

    /// No position stands around: the walk of a member starts again,
    /// or the member is given up. The functions around it stay, with
    /// what they set aside.
    pub(crate) fn restart(&mut self) {
        let serials = self.serials;
        let read_back = self.read_back;
        let functions = std::mem::take(&mut self.functions)
            .into_iter()
            .map(|around| Around { flows: 0, ..around })
            .collect();
        *self = Self {
            serials,
            read_back,
            functions,
            ..Self::default()
        };
    }
}

impl Computes {
    /// Whether the part computed is the value of a definition at the top
    /// level, or the content of a cell of static memory: where only terms
    /// stand.
    #[must_use]
    fn at_the_top_level(self) -> bool {
        match self {
            Computes::Always | Computes::Meeting | Computes::UpToVariables => false,
            Computes::WhereFree | Computes::Never | Computes::Content => true,
        }
    }
}

//! The type of `main` (`language/library.md`, `main`): a function that
//! runs, of a binder `Effects(.Nil)` and the binders its body is entered
//! under, whose result is `(effects: Effects(_))`, `Exited`, or a
//! `Result` of the two. A field before the last of the tuple is a
//! `List(Event)`, as the `_` of a result is an erased field before the
//! one that reads it.
//!
//! **What the body is entered under.** After `Effects(.Nil)`, the binders
//! the first thread holds where the program starts, in this order: its
//! `Mask` at `.Top`, `Mask(first, .Top)`; what it owes, `Obligations(first,
//! .Nil)`; the whole `Device` of declared values of type `Pointer(T)`,
//! each once; and the whole `Access` to each cell of static memory,
//! with the content it starts with (`language/values.md`,
//! `memory.static`), each once. They are binders of `main`, so nothing
//! makes them: no term can, and the one function they are given is the
//! one the program runs. A cell of static memory is read off its address,
//! the mention of a member declared one (`Declaration::StaticCell`), so
//! no other address is given an access from nothing.
//! Each is read by the known name the library states of it
//! (`Known::Mask`, whose companion `first` is the first thread,
//! `Known::Obligations`, `Known::Device`), so any library that states
//! them is read alike. Whoever proposes the type gives the binders it
//! finds, and the rule says whether each may stand there; each may be
//! missing, which gives the body less.
//!
//! **What its body may leave** at each exit (`left_in_main`): the `Mask`
//! at `.Top`, the `Obligations` of the first thread owing anything, any
//! `Device`, and an `Access` at an address inside a cell of static
//! memory whose content is `.Uninitialized` or of class `free`: the
//! program ends there, and so does the cell, as a cell ends
//! (`language/memory.md`, A cell and its content), which a content used
//! once cannot (`NotForgettable`, LUS4006). The rule of a function marks the body of a function of
//! this type that is the whole value of a definition (`binders.rs`), and
//! only there is a token of one of these types taken with nothing
//! written.
//!
//! **Where a build starts** (`language/compilation.md`, Symbols): at its
//! roots, `main` and each symbol of the root module, a `public`
//! definition that runs with no `Type` binder or key, or the definition
//! such a function its value names, as an alias. Each is a copy whose
//! every binder has no value (`root_of_build`), from which the build
//! walks its copies once every block they read stands (`luminus_rules`,
//! `copies/build.rs`). Which definitions are `main` and `public` the
//! checker says, which reads the module; the rule says which is a root.
//!
//! Each type is read by the known name the library states of it
//! (`Known::Effects`, `Event`, `Exited`, `Result`, `List`), whose shape
//! the rules check where it is stated (`luminus_rules`, `known.rs`), so
//! no member is read by its name.
//!
//! Time: one telescope of the type of `main` and of the tuple it gives,
//! a weak head and a known name for each part read, and a comparison of
//! each declared address with those before it. Space: the telescopes and
//! the addresses.

use luminus_rules_conversion::checked::ComputedArgument;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::CheckedForRules;
use luminus_rules_conversion::rules_only::KnownForRules;
use luminus_rules_conversion::rules_only::QuestionsForRules;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_rules_use_count::layer::{HoldsCountKept, ReadsCountKept};
use luminus_rules_use_count::replay::compiled::Copy;
use luminus_rules_use_count::rules_only::LogReadsForRules;
use luminus_terms::{Kind, Known};
use luminus_values::enumerations::BoundForm;

use crate::kernel::layer::Typing;
use crate::kernel::typed::Typed;
use crate::value::{Global, Value};
use luminus_rules_block_in_work::run::{Rule, Wrong};

/// Which binder the type of `main` may have next.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Entered {
    Effects,
    Mask,
    Obligations,
    Devices,
    Cells,
}

/// What a binder `main` is entered under names.
enum Binder {
    /// The first thread, which its `Mask` names.
    First(Global),
    /// What the first thread owes.
    Owed,
    /// The declared address of a `Device`.
    Address(Global),
    /// A cell of static memory.
    Cell(Global),
}

impl Typing<'_, '_> {
    /// Whether a type is one of the three of `main`, with the binders its
    /// body is entered under.
    ///
    /// # Errors
    ///
    /// `WrongMain` where it is none of them, and the bound of the check.
    pub fn main_fits(&mut self, type_: Value) -> Rule<()> {
        match self.main_entered(type_)? {
            Some(_) => Ok(()),
            None => Err(Wrong::WrongMain.into()),
        }
    }

    /// The copy a root of a build starts at, a member of a block that
    /// stood: for `main`, its copy whose every binder has no value; for a
    /// `public` definition, the same where it is a symbol, a function that
    /// runs and whose every binder is held, which no `Type` binder or key
    /// is, read through each alias its value names. None for any other,
    /// which is no root. O(the aliases followed, and the binders of the
    /// root).
    ///
    /// # Errors
    ///
    /// The bound of the check.
    pub fn root_of_build(&mut self, global: Global, main: bool) -> Rule<Option<Copy>> {
        let mut mention = self.machine.by_rule(global)?;
        // An alias names its symbol: each step reads a definition that
        // stood, and no definition names itself.
        if !main {
            loop {
                let Some((_, body)) = self
                    .machine
                    .declaration(self.writer, mention.global())
                    .and_then(luminus_terms::Declaration::definition)
                else {
                    return Ok(None);
                };
                let form = self.machine.form(self.writer, mention.reading(), body);
                if form.function().is_some() {
                    break;
                }
                let Some((target, site)) = form.mention() else {
                    return Ok(None);
                };
                mention = self
                    .machine
                    .mention_of(self.writer, mention.reading(), target, site)?;
            }
        }
        let type_ = self.machine.declared_type(self.writer, mention)?;
        let Some(closure) = self.converting().settled_head(type_)?.function_type() else {
            return Ok(None);
        };
        let mut telescope = self.converting().telescope_of(closure)?;
        if !main {
            if telescope.kind() != Some(Kind::Runs) {
                return Ok(None);
            }
            while telescope.given() < telescope.count() {
                let binder = self.converting().next_binder(&telescope)?;
                let type_ = self.converting().parameter(&telescope)?;
                let computed =
                    self.converting()
                        .computed_argument(telescope.kind(), &binder, type_)?;
                if computed != ComputedArgument::Held {
                    return Ok(None);
                }
                self.converting().bind(&mut telescope)?;
            }
        }
        Ok(Some(Copy {
            mention,
            values: vec![None; telescope.count() as usize],
        }))
    }

    /// Where a type is one of the three of `main`, the first thread its
    /// `Mask` binder names, where it has one.
    pub(super) fn main_entered(&mut self, type_: Value) -> Rule<Option<Option<Global>>> {
        if self
            .converting()
            .settled_head(type_)?
            .function_type()
            .is_none()
        {
            return Ok(None);
        }
        let mut telescope = self.converting().telescope(type_)?;
        if telescope.count() == 0 || telescope.kind() != Some(Kind::Runs) {
            return Ok(None);
        }
        let given = self.converting().parameter(&telescope)?;
        self.converting().bind(&mut telescope)?;
        // `Effects(.Nil)`: the empty list, its first constructor.
        let Some([done]) = self.known_at::<1>(given, Known::Effects)? else {
            return Ok(None);
        };
        if !self.converting().is_empty_list(done)? {
            return Ok(None);
        }
        let mut stage = Entered::Effects;
        let mut first = None;
        let mut addresses: Vec<Global> = Vec::new();
        let mut cells: Vec<Global> = Vec::new();
        while telescope.given() < telescope.count() {
            let given = self.converting().parameter(&telescope)?;
            let Some((next, named)) = self.entered_binder(given, first)? else {
                return Ok(None);
            };
            if next < stage || (next == stage && !matches!(next, Entered::Devices | Entered::Cells))
            {
                return Ok(None);
            }
            match named {
                Binder::First(thread) => first = Some(thread),
                Binder::Address(address) => {
                    for &before in &addresses {
                        if self.machine.same_global(before, address) {
                            return Ok(None);
                        }
                    }
                    addresses.push(address);
                }
                Binder::Cell(cell) => {
                    for &before in &cells {
                        if self.machine.same_global(before, cell) {
                            return Ok(None);
                        }
                    }
                    cells.push(cell);
                }
                Binder::Owed => {}
            }
            stage = next;
            self.converting().bind(&mut telescope)?;
        }
        let result = self.converting().result(&telescope)?;
        let fits = if self.known_at::<0>(result, Known::Exited)?.is_some()
            || self.effects_back(result)?
        {
            true
        } else {
            match self.known_at::<2>(result, Known::Result)? {
                Some([back, exited]) => {
                    self.effects_back(back)? && self.known_at::<0>(exited, Known::Exited)?.is_some()
                }
                None => false,
            }
        };
        Ok(fits.then_some(first))
    }

    /// What a binder after the first of a type of `main` is, where it is
    /// one its body may be entered under: the `Mask` of the first thread
    /// at `.Top`, with that thread; what that thread owes, nothing, after
    /// it; or the whole `Device` of a declared address.
    fn entered_binder(
        &mut self,
        type_: Value,
        first: Option<Global>,
    ) -> Rule<Option<(Entered, Binder)>> {
        let Some((known, global, given)) = self.known_with_global(type_)? else {
            return Ok(None);
        };
        Ok(match (known, &given[..]) {
            (Known::Mask { first: thread, .. }, [at, bound]) => {
                let thread = self.converting().companion(global, thread)?;
                let bound = self.converting().weak_head(*bound)?;
                let top = self.machine.constructor_of(self.writer, bound)?;
                (self.is_mention_of(*at, thread)?
                    && top.is_some_and(|top| top.number() == BoundForm::Top.number()))
                .then_some((Entered::Mask, Binder::First(thread)))
            }
            (Known::Obligations { .. }, [thread, owed]) => match first {
                Some(first)
                    if self.is_mention_of(*thread, first)?
                        && self.converting().is_empty_list(*owed)? =>
                {
                    Some((Entered::Obligations, Binder::Owed))
                }
                _ => None,
            },
            (Known::Device, [_, at, part]) => {
                let Some(address) = self.declared_address(*at)? else {
                    return Ok(None);
                };
                self.is_whole(type_, *part)?
                    .then_some((Entered::Devices, Binder::Address(address)))
            }
            (
                Known::Former {
                    memory: Some(luminus_terms::Memory::Access),
                    ..
                },
                [_, at, content, part],
            ) => {
                let Some((_, starts)) = self.converting().cell_of_static_memory(*at)? else {
                    return Ok(None);
                };
                let Some(cell) = self
                    .converting()
                    .settled_head(*at)?
                    .member_applied(self.machine.region())
                else {
                    return Ok(None);
                };
                let cell = cell.global();
                let started = match self.content_value(*content)? {
                    Some(Some(value)) => self.converting().converts_as_it_stands(value, starts)?,
                    _ => false,
                };
                (started && self.is_whole(type_, *part)?)
                    .then_some((Entered::Cells, Binder::Cell(cell)))
            }
            _ => None,
        })
    }

    /// Whether a token is an `Access` at an address inside a cell of
    /// static memory, and then whether `main` may leave it at an exit: its
    /// content is `.Uninitialized`, or of class `free`, so the cell may
    /// end there. None for any other token. O(the steps of the address
    /// and the class of its type).
    fn in_static_memory(&mut self, type_: Value) -> Rule<Option<bool>> {
        let Some((
            Known::Former {
                memory: Some(luminus_terms::Memory::Access),
                ..
            },
            given,
        )) = self.converting().known_applied(type_)?
        else {
            return Ok(None);
        };
        let [of, at, content, _] = given[..] else {
            return Ok(None);
        };
        if !matches!(
            self.converting().allocation(at)?,
            Some(luminus_rules_conversion::addresses::Allocation::Static(_))
        ) {
            return Ok(None);
        }
        if matches!(self.content_value(content)?, Some(None)) {
            return Ok(Some(true));
        }
        match self.forgettable(of) {
            Ok(()) => Ok(Some(true)),
            Err(luminus_rules_block_in_work::run::Refusal::Wrong(Wrong::NotForgettable)) => {
                Ok(Some(false))
            }
            Err(refusal) => Err(refusal),
        }
    }

    /// The declared value a value mentions, where it is a declared value of
    /// a type `Pointer(T)`: an address the linker gives. That `T` is the
    /// type the `Device` holds is the rule of the `Device`'s own binders,
    /// which typed it.
    fn declared_address(&mut self, value: Value) -> Rule<Option<Global>> {
        let Some(rigid) = self
            .converting()
            .settled_head(value)?
            .member_applied(self.machine.region())
        else {
            return Ok(None);
        };
        if rigid.given().count() > 0 {
            return Ok(None);
        }
        let global = rigid.global();
        if !self
            .machine
            .declaration(self.writer, global)
            .and_then(luminus_terms::Declaration::external)
            .is_some()
        {
            return Ok(None);
        }
        let declared = self.machine.type_by_rule(self.writer, global)?;
        Ok(match self.converting().known_applied(declared)? {
            Some((
                Known::Former {
                    memory: Some(luminus_terms::Memory::Pointer),
                    ..
                },
                _,
            )) => Some(global),
            _ => None,
        })
    }

    /// Whether a value is the mention of a member with no argument.
    fn is_mention_of(&mut self, value: Value, global: Global) -> Rule<bool> {
        let Some(rigid) = self
            .converting()
            .settled_head(value)?
            .member_applied(self.machine.region())
        else {
            return Ok(false);
        };
        Ok(self.machine.same_global(rigid.global(), global) && rigid.given().count() == 0)
    }

    /// Whether the body of `main` may leave a token of this type at an
    /// exit (`language/library.md`, `main`): the `Mask` of the first
    /// thread at `.Top`, the `Obligations` of the first thread owing
    /// anything, and any `Device`. O(one known name and its arguments).
    fn may_be_left_in_main(&mut self, type_: Value, first: Option<Global>) -> Rule<bool> {
        let Some((known, _, given)) = self.known_with_global(type_)? else {
            return Ok(false);
        };
        Ok(match (known, &given[..], first) {
            (Known::Mask { .. }, _, Some(first)) => match self.entered_binder(type_, None)? {
                Some((Entered::Mask, Binder::First(thread))) => {
                    self.machine.same_global(thread, first)
                }
                _ => false,
            },
            (Known::Obligations { .. }, [thread, _], Some(first)) => {
                self.is_mention_of(*thread, first)?
            }
            (Known::Device, _, _) => true,
            _ => false,
        })
    }

    /// The rule of a token the body of `main` leaves at an exit: where the
    /// function in work is the body of `main` and the token's type is one
    /// `main` may leave, the token is taken there as a binder held
    /// `tracked` takes it, so it is used once, and nothing is written. O(the
    /// type's known name).
    ///
    /// # Errors
    ///
    /// `Malformed` where the function in work is no body of `main`, or the
    /// token is not of a type it may leave: whoever asked proposed what
    /// no rule allows. `NotForgettable` where it is an access inside a
    /// cell of static memory that holds a content used once (LUS4006).
    /// `Misplaced` where the token stands elsewhere, and the bound of the
    /// check.
    pub fn left_in_main(&mut self, token: Typed) -> Rule<()> {
        let Some(first) = self.count_kept().main_in_work() else {
            return Err(Wrong::malformed().into());
        };
        let type_ = token.type_();
        match self.in_static_memory(type_)? {
            Some(true) => {}
            Some(false) => return Err(Wrong::NotForgettable.into()),
            None if self.may_be_left_in_main(type_, first)? => {}
            None => return Err(Wrong::malformed().into()),
        }
        self.token_begins(type_)?;
        self.take_place(&token)?;
        self.count_kept_mut().leave();
        Ok(())
    }

    /// The known name of the head of a value, its member and its
    /// arguments.
    fn known_with_global(&mut self, value: Value) -> Rule<Option<(Known, Global, Vec<Value>)>> {
        let Some(rigid) = self
            .converting()
            .settled_head(value)?
            .member_applied(self.machine.region())
        else {
            return Ok(None);
        };
        let global = rigid.global();
        Ok(self
            .converting()
            .known_applied(value)?
            .map(|(known, given)| (known, global, given)))
    }

    /// Whether a type is `(effects: Effects(_))`: a tuple whose last field
    /// is `Effects` at a list, each field before it a `List(Event)`.
    fn effects_back(&mut self, type_: Value) -> Rule<bool> {
        if self
            .converting()
            .settled_head(type_)?
            .tuple_type()
            .is_none()
        {
            return Ok(false);
        }
        let mut telescope = self.open(type_)?;
        let Some(last) = telescope.count().checked_sub(1) else {
            return Ok(false);
        };
        for _ in 0..last {
            let field = self.converting().parameter(&telescope)?;
            let Some([item]) = self.known_at::<1>(field, Known::List)? else {
                return Ok(false);
            };
            if self.known_at::<0>(item, Known::Event)?.is_none() {
                return Ok(false);
            }
            self.converting().bind(&mut telescope)?;
        }
        let field = self.converting().parameter(&telescope)?;
        Ok(self.known_at::<1>(field, Known::Effects)?.is_some())
    }

    /// The arguments of a value that is `known` applied to `N` of them, at
    /// its weak head; none for any other value.
    fn known_at<const N: usize>(&mut self, value: Value, known: Known) -> Rule<Option<[Value; N]>> {
        Ok(match self.converting().known_applied(value)? {
            Some((found, arguments)) if found == known => arguments.try_into().ok(),
            _ => None,
        })
    }
}

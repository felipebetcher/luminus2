//! The members a name, a role or an instance finds, a part of the
//! checker (`checker.rs`, `Checker::members`): the tables of the file and
//! of the run, read, beside what the block in work declares as it goes,
//! read with them (its names, its types and their constructors, the roles
//! it plays, the instances it declares), what the block read of the run
//! (the roles of modules below it, the operations of numbers, what fields
//! of instances hold), and what it gives where it ends (the places of its
//! members, the symbols of its externals, the reasons of its members, the
//! shapes the run admits). The lookups of a role, an instance and a name
//! over these tables are in `roles.rs`, `resolve.rs` and
//! `main_of_build.rs`, over the methods of this part.
//!
//! **An attempt.** Each table changed in place comes back by its trail,
//! and each list that only grows by its length. What was read stays
//! read, for the answer that leaves the attempt; a memo of what is
//! frozen and the shapes admitted change no answer; the places of the
//! members come back with the members the attempt reserved
//! (`forget_places_since`). O(1) to mark; going back O(what changed
//! since).

use std::sync::Arc;

use luminus_diagnostics::Diagnostic;
use luminus_names::names::{Constructor, Module, Names, Place, Program, Slot};
use luminus_names::role_table::Role;
use luminus_rules::terms::{Block, Member};
use luminus_structures::{Map, Part, Trail, TrailMark, TrailedMap};

use crate::logs::Appended;

/// A name of the block in work.
#[derive(Clone, Copy)]
pub struct Own {
    pub statement: u32,
    /// None where the definition failed and left no type.
    pub member: Option<Member>,
    /// Whether the statement that gives its body was met.
    pub defined: bool,
    /// What the attributes of its forward declaration carry to its
    /// definition.
    pub ahead: crate::attributes::Ahead,
}

/// What the field of an instance holds, once read: the member, and
/// whether it gives a tuple, an operation of the machine.
type Held<'s> = (&'s Arc<Block>, Member, bool);

/// A change made in place to the table of the block's types, as what
/// undoes it.
enum Change {
    /// A `type` of the block in work was declared.
    Former(Member),
    /// A constructor of it was.
    Constructor(Member),
}

/// The tables of the members of the file, of the run and of the block in
/// work.
pub struct Members<'s> {
    /// The roles a decider of the search answers a goal of, which the
    /// askers read (`luminus_checker_unification`, `unify.rs`, `answers`): data the search
    /// registers (`luminus_checker_search`, `table.rs`, `DECIDED`), given where the
    /// checker is made.
    decided: &'static [Role],
    names: &'s Names,
    /// The modules of the run.
    program: &'s Program,
    /// The roles read of other modules, each once.
    roles_read: Vec<Role>,
    /// The roles the block in work plays, each once a statement declared
    /// it and it stood (`luminus_checker`, `roles.rs`, `state_role`).
    roles_in_work: Vec<(Role, Member)>,
    /// The instances the block in work declares, by their slot, each once
    /// its statement declared it (`luminus_checker`, `statement.rs`, `state_instance`).
    instances_in_work: Vec<(Slot, Member)>,
    /// The names of the instances of the block in work whose type failed.
    instances_failed: Vec<(&'s str, u32)>,
    /// The operations of numbers this block read as it began, those its
    /// file and the modules below had not (`luminus_checker`, `called.rs`,
    /// `read_number_operations`), for the table of the run.
    numbers: Vec<luminus_names::NumberOperation>,
    /// What the field of the instance at a former holds, once read
    /// (`luminus_checker_goals`, `decisions.rs`, `held`): a memo of the run, which
    /// changes no answer.
    // tidy(table): an answer read again, off with `Shortcuts::kept`: the member a field of an
    // instance holds, read off the table of instances, which no refinement gives
    held: Map<(luminus_names::names::Key, luminus_names::operations::Held), Option<Held<'s>>>,
    // tidy(table): no answer: the members the block binds by name
    own: TrailedMap<&'s str, Own>,
    /// Read anywhere; written through `declare_former` and
    /// `declare_constructor` alone.
    // tidy(table): no answer: the constructors of each `type` of the block
    own_types: Map<Member, Vec<Constructor>>,
    /// What undoes each change made in place to `own_types` while an
    /// attempt is open (`Change`).
    changes: Trail<Change>,
    /// The rules of the run, which admits the block of each shape as the
    /// `type` that is it is written (`luminus_checker`, `local.rs`, `unbound_type`).
    admissions: &'s mut luminus_rules::Admissions,
    /// Where each member of the block was reserved, by its number.
    places: Vec<Place>,
    /// The externals of the block that cross to C (`luminus_checker_unification`, `crossing.rs`).
    symbols: Appended<luminus_names::names::ExternalSymbol>,
    /// The reasons found for the members that have their bodies.
    reasons: Appended<(Member, luminus_rules::Reason)>,
}

/// Where the tables stood as an attempt began.
pub struct Mark {
    roles_in_work: usize,
    instances_in_work: usize,
    instances_failed: usize,
    own: TrailMark,
    changes: TrailMark,
    symbols: usize,
    reasons: usize,
}

/// What the parts leave where the block ends (`Checker::into_ended`).
pub struct Ended<'s> {
    pub admissions: &'s mut luminus_rules::Admissions,
    /// The rules' note of the errors said, for the admission of the
    /// block.
    pub errors_said: luminus_rules::ErrorsSaid,
    pub places: Vec<Place>,
    pub roles_read: Vec<luminus_names::role_table::Role>,
    pub roles: Vec<(luminus_names::role_table::Role, Member)>,
    pub instances: Vec<(luminus_names::names::Slot, Member)>,
    pub numbers: Vec<luminus_names::NumberOperation>,
    pub instances_failed: Vec<(&'s str, u32)>,
    /// What the block said, in order.
    pub diagnostics: Vec<Diagnostic<Place>>,
    /// The symbols of the externals the block kept.
    pub symbols: Vec<luminus_names::names::ExternalSymbol>,
    // tidy(table): no answer: the constructors of each `type` of the block, as the state left them
    // where the block ends
    pub own_types: Map<Member, Vec<Constructor>>,
}

impl<'s> Members<'s> {
    /// The tables of a block of the file `names`, in the run `program`,
    /// with nothing declared yet.
    pub(crate) fn new(
        (names, program): (&'s Names, &'s Program),
        admissions: &'s mut luminus_rules::Admissions,
        decided: &'static [Role],
    ) -> Self {
        Self {
            decided,
            names,
            program,
            roles_read: Vec::new(),
            roles_in_work: Vec::new(),
            instances_in_work: Vec::new(),
            instances_failed: Vec::new(),
            numbers: Vec::new(),
            held: Map::default(),
            own: TrailedMap::default(),
            own_types: Map::default(),
            changes: Trail::new(),
            admissions,
            places: Vec::new(),
            symbols: Appended::default(),
            reasons: Appended::default(),
        }
    }

    pub fn names(&self) -> &'s Names {
        self.names
    }

    pub fn program(&self) -> &'s Program {
        self.program
    }

    pub fn decided(&self) -> &'static [Role] {
        self.decided
    }

    /// The constructors of a `type`, where the member is one.
    pub fn constructors(
        &self,
        block: Option<&Arc<Block>>,
        member: Member,
    ) -> Option<&[Constructor]> {
        match block {
            None => self.own_types.get(&member).map(Vec::as_slice),
            Some(block) => {
                luminus_names::outside::constructors(self.names, self.program, block, member)
            }
        }
    }

    /// The module of a block, where it is of another file.
    pub fn home(&self, block: Option<&Arc<Block>>) -> Option<&'s Arc<Module>> {
        let program: &'s Program = self.program;
        program.home(Arc::as_ptr(block?) as usize)
    }

    /// Declares a `type` of the block in work, with no constructor yet.
    pub fn declare_former(&mut self, former: Member) {
        self.own_types.insert(former, Vec::new());
        self.changes.record(|| Change::Former(former));
    }

    /// Declares a constructor of a `type` declared.
    pub fn declare_constructor(&mut self, former: Member, constructor: Constructor) {
        self.own_types
            .get_mut(&former)
            .expect("the type is there")
            .push(constructor);
        self.changes.record(|| Change::Constructor(former));
    }

    pub fn own_types(&self) -> &Map<Member, Vec<Constructor>> {
        &self.own_types
    }

    pub fn own(&self) -> &TrailedMap<&'s str, Own> {
        &self.own
    }

    /// A name of the block in work.
    pub fn name_own(&mut self, name: &'s str, own: Own) {
        self.own.insert(name, own);
    }

    /// Where each member of the block was reserved, by its number.
    pub fn places(&self) -> &[Place] {
        &self.places
    }

    /// A member reserved, at the place its errors are reported.
    pub fn reserved_at(&mut self, place: Place) {
        self.places.push(place);
    }

    /// The places of the members reserved since the first `members` are
    /// gone with them (`TermBuilder::forget_reserved_since`).
    pub(crate) fn forget_places_since(&mut self, members: usize) {
        self.places.truncate(members);
    }

    /// The roles the block in work plays, in the order declared.
    pub(crate) fn roles_in_work(&self) -> &[(Role, Member)] {
        &self.roles_in_work
    }

    /// A role the block in work plays.
    pub fn role_declared(&mut self, role: Role, member: Member) {
        self.roles_in_work.push((role, member));
    }

    /// A role of a module of roles below the file is read, which the
    /// block rests on: kept once.
    pub(crate) fn role_read(&mut self, role: Role) {
        if !self.roles_read.contains(&role) {
            self.roles_read.push(role);
        }
    }

    /// The instances the block in work declares, by their slot.
    pub(crate) fn instances_in_work(&self) -> &[(Slot, Member)] {
        &self.instances_in_work
    }

    /// An instance the block in work declares, at its slot.
    pub fn instance_declared(&mut self, slot: Slot, member: Member) {
        self.instances_in_work.push((slot, member));
    }

    /// Whether the block in work declares an instance at a slot.
    pub fn declares_instance(&self, slot: Slot) -> bool {
        self.instances_in_work.iter().any(|(at, _)| *at == slot)
    }

    /// The instances of the block in work whose type failed, by name and
    /// statement.
    pub(crate) fn instances_failed(&self) -> &[(&'s str, u32)] {
        &self.instances_failed
    }

    /// An instance of the block in work whose type failed.
    pub fn instance_failed(&mut self, name: &'s str, statement: u32) {
        self.instances_failed.push((name, statement));
    }

    /// Keeps an operation of numbers the block read as it began.
    pub fn number_read(&mut self, number: luminus_names::NumberOperation) {
        self.numbers.push(number);
    }

    /// Whether the run, the file or this block read the operation of
    /// numbers at the former that plays `role`.
    pub fn number_known(
        &self,
        role: Role,
        operation: luminus_names::operations::Operation,
    ) -> bool {
        self.names.number_read(role, operation)
            || self.program.number_read(role, operation)
            || self
                .numbers
                .iter()
                .any(|(its, read, _)| (*its, *read) == (role, operation))
    }

    /// The operation of numbers a member is, read by this block, its file
    /// or a module of the run (`luminus_names`, `operations.rs`). O(1)
    /// expected, and the few this block read.
    pub fn operation_of(
        &self,
        block: &Arc<Block>,
        member: Member,
    ) -> Option<luminus_names::operations::Operation> {
        let read = self.numbers.iter().find_map(|(_, operation, held)| {
            let (its, at) = held.as_ref()?;
            (Arc::ptr_eq(its, block) && *at == member).then_some(*operation)
        });
        read.or_else(|| self.names.operation_of(block, member))
            .or_else(|| self.program.operation_of(block, member))
    }

    pub fn held(
        &self,
    ) -> &Map<(luminus_names::names::Key, luminus_names::operations::Held), Option<Held<'s>>> {
        &self.held
    }

    /// What the field of the instance at a former holds, kept
    /// (`luminus_checker_goals`, `decisions.rs`, `held`).
    pub fn hold(
        &mut self,
        key: (luminus_names::names::Key, luminus_names::operations::Held),
        found: Option<Held<'s>>,
    ) {
        self.held.insert(key, found);
    }

    /// The reasons the rules logged for members of the block.
    pub fn reasons(&self) -> &[(Member, luminus_rules::Reason)] {
        &self.reasons
    }

    /// Keeps the reasons the rules logged for members of the block.
    pub fn add_reasons(
        &mut self,
        reasons: impl IntoIterator<Item = (Member, luminus_rules::Reason)>,
    ) {
        self.reasons.extend(reasons);
    }

    /// Forgets the reasons logged for `members`, which their walk again
    /// logs anew.
    pub fn forget_reasons_of(&mut self, members: &[Member]) {
        self.reasons.retain(|(of, _)| !members.contains(of));
    }

    /// The symbols of the externals the block kept.
    pub fn symbols(&self) -> &[luminus_names::names::ExternalSymbol] {
        &self.symbols
    }

    /// Keeps the symbol of an external for the table of the run.
    pub fn keep_symbol(&mut self, symbol: luminus_names::names::ExternalSymbol) {
        self.symbols.push(symbol);
    }

    pub fn admissions(&mut self) -> &mut luminus_rules::Admissions {
        self.admissions
    }

    /// What the tables leave where the block ends, with what the block
    /// said and the rules' note of it.
    pub(crate) fn into_ended(
        self,
        (diagnostics, errors_said): (Vec<Diagnostic<Place>>, luminus_rules::ErrorsSaid),
    ) -> Ended<'s> {
        Ended {
            admissions: self.admissions,
            errors_said,
            diagnostics,
            places: self.places,
            roles_read: self.roles_read,
            roles: self.roles_in_work,
            instances: self.instances_in_work,
            instances_failed: self.instances_failed,
            numbers: self.numbers,
            symbols: self.symbols.into_vec(),
            own_types: self.own_types,
        }
    }
}

/// Every field is named in `mark`, with how it comes back (the module's
/// header, An attempt).
impl Part for Members<'_> {
    type Mark = Mark;

    fn mark(&mut self) -> Mark {
        let Self {
            // Read, not written, or written only as the block begins.
            decided: _,
            names: _,
            program: _,
            numbers: _,
            // What was read stays read, for the answer that leaves it.
            roles_read: _,
            // A memo of what is frozen.
            held: _,
            // A shape admitted is one block for each shape, whoever
            // admits it.
            admissions: _,
            // One for each member, taken back where an attempt given up
            // takes back the members it reserved (`forget_places_since`).
            places: _,
            // Comes back by `changes`.
            own_types: _,
            roles_in_work,
            instances_in_work,
            instances_failed,
            own,
            changes,
            symbols,
            reasons,
        } = self;
        Mark {
            roles_in_work: roles_in_work.len(),
            instances_in_work: instances_in_work.len(),
            instances_failed: instances_failed.len(),
            own: own.mark(),
            changes: changes.mark(),
            symbols: symbols.mark(),
            reasons: reasons.mark(),
        }
    }

    fn keep(&mut self, mark: Mark) {
        self.own.keep(mark.own);
        self.changes.commit(mark.changes);
        self.symbols.keep(mark.symbols);
        self.reasons.keep(mark.reasons);
    }

    fn back(&mut self, mark: Mark) {
        self.symbols.back(mark.symbols);
        self.reasons.back(mark.reasons);
        self.own.back(mark.own);
        let own_types = &mut self.own_types;
        self.changes.back(mark.changes, |change| match change {
            Change::Former(former) => {
                own_types.remove(&former);
            }
            Change::Constructor(former) => {
                if let Some(constructors) = own_types.get_mut(&former) {
                    constructors.pop();
                }
            }
        });
        self.roles_in_work.truncate(mark.roles_in_work);
        self.instances_in_work.truncate(mark.instances_in_work);
        self.instances_failed.truncate(mark.instances_failed);
    }
}

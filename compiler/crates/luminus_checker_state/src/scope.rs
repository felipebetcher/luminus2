//! The scope of the walk, a part of the checker (`checker.rs`,
//! `Checker::scope`): the names in scope and what each binder stands for,
//! and what the walk stands under besides its binders (`Surrounding`).
//!
//! **Names.** The names in scope are a stack of entries, one for each
//! binder open in the builder, and a map from a name to its innermost
//! entry, each entry keeping the one it hides. Entering a binder, leaving
//! one and finding a name are O(1). Every binder that was ever in scope
//! keeps a record: its name, its level and the binder outside it. So the
//! scopes of a statement are a tree, of which the stack is one path, and
//! a scope is named by its innermost binder in O(1).
//!
//! **Origins.** A binder of a join point, a loop or a label that is
//! handed a local around it stands for that local: its origin is the
//! local's, and each binder is an origin of its own otherwise. A second
//! map, from an origin to its innermost entry, finds what stands for a
//! local where the walk is, whatever its name, and a local with none:
//! O(1), as a name is.
//!
//! **Going back to a scope.** A walk that waited is taken up in the scope
//! it stood in (`luminus_checker`, `steps.rs`), which may have closed.
//! `move_to` leaves the binders down to the first that both scopes share
//! and enters again those of the other, as a persistent array is rerooted
//! (Conchon and Filliâtre, "A persistent union-find data structure",
//! 2007, after Baker): O(the binders between the two scopes), and nothing
//! where the walk stood in a scope that is still open around this one.
//!
//! **An attempt.** The scope comes back to where it stood (`move_to`),
//! each record changed in place by its trail, the map of locals and the
//! logs of how a local is written by theirs. The records of the binders
//! and the versions of what the walk stood under are numberings, which no
//! answer reads as made by the attempt. O(1) to mark; going back O(what
//! changed since and the binders between the two scopes).

use luminus_names::names::Stands;
use luminus_rules::terms::{Class, Member};
use luminus_rules::{Environment, Local};
use luminus_structures::{Map, Part, PersistentMap, Trail, TrailMark, TrailedMap};

/// A binder in scope.
pub struct ScopeEntry<'s> {
    pub name: Option<&'s str>,
    pub local: Local,
    /// The record of the binder.
    pub binder: u32,
    /// The entry of the same name this one hides.
    hidden: Option<usize>,
    /// The entry of the same origin this one hides.
    hidden_origin: Option<usize>,
}

/// When a binder was in scope, and where.
#[derive(Clone, Copy)]
pub struct BinderRecord<'s> {
    pub name: Option<&'s str>,
    /// How many binders stood outside it.
    pub level: u32,
    /// The mark its binder writes, where it is a binder of a function.
    pub mark: Option<Class>,
    /// The binder outside it.
    parent: Option<u32>,
    pub local: Local,
    /// The local it stands for (`Scope::origin_of`).
    origin: Option<Local>,
    /// Whether it is a binding of the source that hides a variable a
    /// loop in work writes (`luminus_checker`, `writes.rs`, `hiding`).
    hides: bool,
    /// Whether the checker made it for itself, and no program wrote it
    /// (`enter_own`).
    own: bool,
}

/// What the walk stands under in its statement, besides its scope: the
/// names bound in the blocks around it to a module or to a field of one,
/// each with how many binders stood outside it, which are no locals and
/// have no term; the member `self` names, inside the function of a
/// definition; and the member `Self` names, inside a `type`. Each change
/// is a version of its own, which is never changed, so a thing made
/// holds where it stood by the number of its version (`InStatement`),
/// and a walk that waits comes back to it. A version shares its map of
/// names with the one before.
#[derive(Clone, Default)]
struct Surrounding<'s> {
    // tidy(table): no answer: the names a block binds to a module, in a version of what the walk
    // stands under, one for each change
    aliases: PersistentMap<&'s str, (&'s Stands, u32)>,
    self_value: Option<Member>,
    self_type: Option<Member>,
}

/// Where a thing stood: the innermost binder of its scope, the
/// environment of the next node there, and what it stood under in its
/// statement, by the version of it (`Surrounding`). Each unknown holds
/// the one it was made in, and a stage that reads a scope for it stands
/// there (`luminus_checker_unification`, `unify.rs`, `in_own_scope`); a walk kept to be taken up
/// and a call of a join point with a fuel stand where their unknown
/// does.
#[derive(Clone, Copy)]
pub struct Standing {
    pub scope: Option<u32>,
    pub environment: Environment,
    pub surrounding: u32,
}

impl Standing {
    /// Where it stood in its statement, its scope aside.
    pub(crate) fn in_statement(self) -> InStatement {
        InStatement {
            surrounding: self.surrounding,
        }
    }
}

/// Where a thing stood in its statement, besides its scope: the version
/// of what the walk stood under (`Surrounding`).
#[derive(Clone, Copy)]
pub(crate) struct InStatement {
    surrounding: u32,
}

impl InStatement {
    /// Where it stood, in the scope named by `scope`, the writer standing
    /// in `environment`.
    pub(crate) fn standing(self, scope: Option<u32>, environment: Environment) -> Standing {
        Standing {
            scope,
            environment,
            surrounding: self.surrounding,
        }
    }
}

/// A change the scope made in place to a record, as what undoes it.
enum Change {
    /// A binder was marked as hiding a written variable.
    Hides { binder: u32, before: bool },
    /// The local entered at `at` came to stand for `origin`
    /// (`stands_for`), where it hid `hidden_origin`.
    Origin {
        binder: u32,
        at: usize,
        local: Local,
        origin: Local,
        before: Option<Local>,
        hidden_origin: Option<usize>,
    },
}

/// The names in scope, what each binder stands for, and what the walk
/// stands under besides them.
pub struct Scope<'s> {
    entries: Vec<ScopeEntry<'s>>,
    // tidy(table): no answer: the innermost entry of the scope of each name
    innermost: Map<&'s str, usize>,
    /// The innermost entry of each origin in scope.
    // tidy(table): no answer: the innermost entry of the scope of each origin
    innermost_of: Map<Local, usize>,
    binders: Vec<BinderRecord<'s>>,
    // tidy(table): no answer: the place of each local in scope
    locals: TrailedMap<Local, u32>,
    /// What undoes each change made in place to a record while an
    /// attempt is open (`Change`).
    changes: Trail<Change>,
    /// What the walk stood under in the statement, a version for each
    /// change (`Surrounding`).
    surroundings: Vec<Surrounding<'s>>,
    /// The version in force.
    surrounding: u32,
    /// The part as written that each local bound in front with no name
    /// was bound for, which a message names it by (`luminus_checker_tokens`, `in_front.rs`,
    /// `bound_local`).
    // tidy(table): no answer: the text a local bound with no name was written as
    as_written: TrailedMap<Local, String>,
    /// The erased and `tracked` fields a start gave a value, by the shell
    /// of the start: each field's number and the local with no name that
    /// holds its value, which the mend takes where it is in scope
    /// (`luminus_checker`, `starts.rs`).
    // tidy(table): no answer: the erased fields a start gave a value, by the shell of the start
    started: TrailedMap<Local, Vec<(u32, Local)>>,
}

impl Default for Scope<'_> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            innermost: Map::default(),
            innermost_of: Map::default(),
            binders: Vec::new(),
            locals: TrailedMap::default(),
            changes: Trail::new(),
            surroundings: vec![Surrounding::default()],
            surrounding: 0,
            as_written: TrailedMap::default(),
            started: TrailedMap::default(),
        }
    }
}

/// Where the scope stood as an attempt began.
pub struct Mark {
    here: Option<u32>,
    surrounding: u32,
    locals: TrailMark,
    changes: TrailMark,
    as_written: TrailMark,
    started: TrailMark,
}

impl<'s> Scope<'s> {
    /// Starts a statement with nothing in scope: version 0 names nothing;
    /// the versions after it stay, as an unknown of an earlier statement
    /// holds where it stood by one.
    pub(crate) fn start(&mut self) {
        self.leave(0);
        self.surrounding = 0;
    }

    /// Brings a binder into scope, the innermost. O(1).
    pub fn enter(&mut self, name: Option<&'s str>, local: Local) {
        self.enter_marked(name, local, None);
    }

    /// Brings a binder of a function into scope, with the mark it writes.
    ///
    /// # Panics
    ///
    /// When the local is in scope already: a local has one record, read
    /// by the unknowns made while it is open, and a statement in front
    /// is entered once, under its name, where it is bound (`luminus_checker_tokens`, `in_front.rs`,
    /// `bind`). The rows of an or-pattern enter one local on paths that
    /// leave the scope between them, so no token used up by entering
    /// can stand for this.
    pub fn enter_marked(&mut self, name: Option<&'s str>, local: Local, mark: Option<Class>) {
        self.enter_for(name, local, mark, None, false);
    }

    /// Brings into scope a binder the checker makes for itself, which no
    /// program writes and whose name it never reads: the parts a loop's
    /// head opens and the fuel of a measure (`luminus_checker`,
    /// `loops.rs`, `measure.rs`). It is no hypothesis of a hole
    /// (`language/proofs.md`, Decided arithmetic, Hypotheses, which are
    /// the program's), so no reading of the scope reads its type, which
    /// may hold unknowns that only the end of its part solves
    /// (`is_own`). O(1).
    pub fn enter_own(&mut self, local: Local, mark: Option<Class>) {
        self.enter_for(None, local, mark, None, true);
    }

    /// Whether a local in scope is a binder the checker made for itself
    /// (`enter_own`). O(1).
    pub fn is_own(&self, local: Local) -> bool {
        self.locals
            .get(&local)
            .is_some_and(|&binder| self.binders[binder as usize].own)
    }

    /// Brings into scope a binder that stands for `origin`, a local
    /// handed to a join point, a loop or a label (`luminus_checker`, `loops.rs`, `Handed`):
    /// it is found for that local from here on. O(1).
    pub fn enter_standing_for(
        &mut self,
        name: Option<&'s str>,
        local: Local,
        mark: Option<Class>,
        origin: Local,
    ) {
        self.enter_for(name, local, mark, Some(origin), false);
    }

    fn enter_for(
        &mut self,
        name: Option<&'s str>,
        local: Local,
        mark: Option<Class>,
        origin: Option<Local>,
        own: bool,
    ) {
        assert!(
            self.bound_at(local).is_none(),
            "a local is entered once while it is in scope"
        );
        let binder = self.binders.len() as u32;
        self.binders.push(BinderRecord {
            name,
            level: self.entries.len() as u32,
            mark,
            parent: self.entries.last().map(|entry| entry.binder),
            local,
            origin,
            hides: false,
            own,
        });
        self.locals.insert(local, binder);
        self.push_entry(name, local, binder);
    }

    /// Pushes the entry of a binder, under its name and its origin.
    fn push_entry(&mut self, name: Option<&'s str>, local: Local, binder: u32) {
        let at = self.entries.len();
        let hidden = name.and_then(|name| self.innermost.insert(name, at));
        let hidden_origin = self.innermost_of.insert(self.origin_of(local), at);
        self.entries.push(ScopeEntry {
            name,
            local,
            binder,
            hidden,
            hidden_origin,
        });
    }

    /// How a message names a local: the name of its binder, or the part
    /// as written it was bound for in front, or `_`, as for a name nobody
    /// wrote (`luminus_abstract_syntax::unwritten`).
    pub fn named_local(&self, local: Local) -> &str {
        self.locals
            .get(&local)
            .and_then(|&binder| self.binders[binder as usize].name)
            .filter(|name| !luminus_abstract_syntax::unwritten(name))
            .or_else(|| self.as_written.get(&local).map(String::as_str))
            .unwrap_or("_")
    }

    /// The name a local was bound by and its place in the scope, where
    /// its binder is in scope. O(1).
    pub fn bound_as(&self, local: Local) -> Option<(&'s str, usize)> {
        let level = self.bound_at(local)?;
        Some((
            self.binders[self.entries[level].binder as usize].name?,
            level,
        ))
    }

    /// The place in the scope of a local whose binder is in scope. O(1).
    fn bound_at(&self, local: Local) -> Option<usize> {
        let level = self.binders[*self.locals.get(&local)? as usize].level as usize;
        let entry = self.entries.get(level)?;
        (entry.local == local).then_some(level)
    }

    /// The local a local stands for: itself, or the origin of what the
    /// binder it is handed stands for. O(1).
    pub fn origin_of(&self, local: Local) -> Local {
        self.locals
            .get(&local)
            .and_then(|&binder| self.binders[binder as usize].origin)
            .unwrap_or(local)
    }

    /// How many of the binders `indexed`, entered by an index of the
    /// scope outermost first, still stand where they stood: a binder
    /// stands on the ones below it, so the first that is where it was
    /// says the rest are. O(the binders that left).
    pub fn indexed_standing<T>(&self, indexed: &[T], binder: impl Fn(&T) -> u32) -> usize {
        let mut kept = indexed.len().min(self.entries.len());
        while kept > 0 && self.entries[kept - 1].binder != binder(&indexed[kept - 1]) {
            kept -= 1;
        }
        kept
    }

    /// The innermost local in scope of a name that `skip` does not pass
    /// over, by the chain of the entries that hide one another. O(the
    /// entries of the name passed over).
    pub fn innermost_named_unless(
        &self,
        name: &str,
        skip: impl Fn(&Self, Local) -> bool,
    ) -> Option<Local> {
        let mut at = *self.innermost.get(name)?;
        loop {
            let local = self.entries[at].local;
            if !skip(self, local) {
                return Some(local);
            }
            at = self.entries[at].hidden?;
        }
    }

    /// Marks the binder of `local` as a binding of the source that hides a
    /// variable a loop in work writes. O(1).
    pub fn mark_hiding(&mut self, local: Local) {
        if let Some(&binder) = self.locals.get(&local) {
            let before = std::mem::replace(&mut self.binders[binder as usize].hides, true);
            self.changes.record(|| Change::Hides { binder, before });
        }
    }

    /// Whether the binder of `local` is a binding that hides a variable a
    /// loop in work writes (`mark_hiding`). O(1).
    pub fn hides(&self, local: Local) -> bool {
        self.locals
            .get(&local)
            .is_some_and(|&binder| self.binders[binder as usize].hides)
    }

    /// The local entered last stands for `origin` from here on: a write
    /// of a written variable stands for what the variable stands for, so
    /// its current value is found by its origin, whatever binding hides
    /// its name since. O(1).
    pub fn stands_for(&mut self, local: Local, origin: Local) {
        let Some(&binder) = self.locals.get(&local) else {
            return;
        };
        let at = self.binders[binder as usize].level as usize;
        if self.entries.get(at).map(|entry| entry.local) != Some(local) {
            return;
        }
        let hidden_origin = self.entries[at].hidden_origin;
        match hidden_origin {
            Some(hidden) => self.innermost_of.insert(local, hidden),
            None => self.innermost_of.remove(&local),
        };
        let before = self.binders[binder as usize].origin.replace(origin);
        self.entries[at].hidden_origin = self.innermost_of.insert(origin, at);
        self.changes.record(|| Change::Origin {
            binder,
            at,
            local,
            origin,
            before,
            hidden_origin,
        });
    }

    /// The innermost local in scope that stands for an origin, with its
    /// place in the scope. O(1).
    pub fn standing_for(&self, origin: Local) -> Option<(usize, Local)> {
        let at = *self.innermost_of.get(&origin)?;
        Some((at, self.entries[at].local))
    }

    /// The mark the binder of a local writes, where it is in scope.
    pub fn mark_of_local(&self, local: Local) -> Option<Class> {
        self.locals
            .get(&local)
            .and_then(|&binder| self.binders[binder as usize].mark)
    }

    /// Takes out of scope every binder past the outermost `depth`. O(1)
    /// for each.
    pub fn leave(&mut self, depth: usize) {
        while self.entries.len() > depth {
            let entry = self.entries.pop().expect("the scope is deeper");
            if let Some(name) = entry.name {
                match entry.hidden {
                    Some(hidden) => self.innermost.insert(name, hidden),
                    None => self.innermost.remove(name),
                };
            }
            let origin = self.origin_of(entry.local);
            match entry.hidden_origin {
                Some(hidden) => self.innermost_of.insert(origin, hidden),
                None => self.innermost_of.remove(&origin),
            };
        }
    }

    /// The scope as it is now, by its innermost binder.
    fn here(&self) -> Option<u32> {
        self.entries.last().map(|entry| entry.binder)
    }

    /// Where the walk stands now, the writer standing in `environment`.
    pub fn standing(&self, environment: Environment) -> Standing {
        Standing {
            scope: self.here(),
            environment,
            surrounding: self.surrounding,
        }
    }

    /// Stands where `standing` stood: in its scope, and under its version
    /// of what the walk stands under. O(the binders between the two
    /// scopes).
    pub(crate) fn stand(&mut self, standing: Standing) {
        self.move_to(standing.scope);
        self.surrounding = standing.surrounding;
    }

    /// Makes the scope the one whose innermost binder is `top`: the
    /// binders down to the first the two scopes share are left, and those
    /// of the other entered again. O(the binders between the two).
    fn move_to(&mut self, top: Option<u32>) {
        let mut entered = Vec::new();
        let mut at = top;
        let shared = loop {
            let Some(binder) = at else { break 0 };
            let record = &self.binders[binder as usize];
            let level = record.level as usize;
            if self
                .entries
                .get(level)
                .is_some_and(|entry| entry.binder == binder)
            {
                break level + 1;
            }
            entered.push(binder);
            at = record.parent;
        };
        self.leave(shared);
        for binder in entered.into_iter().rev() {
            let record = &self.binders[binder as usize];
            let (name, local) = (record.name, record.local);
            self.push_entry(name, local, binder);
        }
    }

    /// The innermost binder of a name.
    pub fn find(&self, name: &str) -> Option<&ScopeEntry<'s>> {
        self.innermost.get(name).map(|index| &self.entries[*index])
    }

    /// How many binders stand outside the innermost binder of a name.
    pub fn find_depth(&self, name: &str) -> Option<usize> {
        self.innermost.get(name).copied()
    }

    /// What a name bound to a module, or to a field of one, in a block
    /// around the walk stands for, where no binder inside that block
    /// hides it.
    pub(crate) fn alias(&self, name: &'s str) -> Option<&'s Stands> {
        let (stands, outside) = self.surrounding_in_force().aliases.get(&name)?;
        match self.innermost.get(name) {
            Some(binder) if *binder as u32 >= *outside => None,
            _ => Some(stands),
        }
    }

    /// Binds a name of the block in work to what a path through a module
    /// ends in, from here to the end of the block.
    pub fn bind_alias(&mut self, name: &'s str, stands: &'s Stands) {
        let outside = self.entries.len() as u32;
        let aliases = self
            .surrounding_in_force()
            .aliases
            .with(name, (stands, outside));
        self.surrounding = self.version_with(|surrounding| surrounding.aliases = aliases);
    }

    fn surrounding_in_force(&self) -> &Surrounding<'s> {
        &self.surroundings[self.surrounding as usize]
    }

    /// The version of what the walk stands under that `change` makes of
    /// the one in force, which stays in force. O(1).
    fn version_with(&mut self, change: impl FnOnce(&mut Surrounding<'s>)) -> u32 {
        let mut surrounding = self.surrounding_in_force().clone();
        change(&mut surrounding);
        self.surroundings.push(surrounding);
        self.surroundings.len() as u32 - 1
    }

    /// The version of what the walk stands under in force.
    pub(crate) fn version(&self) -> u32 {
        self.surrounding
    }

    /// Puts a version of what the walk stands under in force, which a
    /// setting kept (`version`).
    pub(crate) fn put_version(&mut self, version: u32) {
        self.surrounding = version;
    }

    /// Puts in force the version of the one in force where `self` and
    /// `Self` name nothing, for a walk in a statement apart; the version
    /// that stood, to put back.
    pub(crate) fn with_no_selves(&mut self) -> u32 {
        let before = self.surrounding;
        self.surrounding = self.version_with(|surrounding| {
            (surrounding.self_value, surrounding.self_type) = (None, None);
        });
        before
    }

    pub fn entries(&self) -> &[ScopeEntry<'s>] {
        &self.entries
    }

    pub fn binders(&self) -> &[BinderRecord<'s>] {
        &self.binders
    }

    pub fn locals(&self) -> &TrailedMap<Local, u32> {
        &self.locals
    }

    /// The member `self` names where the walk stands.
    pub fn self_value(&self) -> Option<Member> {
        self.surrounding_in_force().self_value
    }

    /// The member `Self` names where the walk stands.
    pub fn self_type(&self) -> Option<Member> {
        self.surrounding_in_force().self_type
    }

    /// What `self` and `Self` name in a version of what the walk stands
    /// under.
    pub fn selves_at(&self, version: u32) -> (Option<Member>, Option<Member>) {
        let surrounding = &self.surroundings[version as usize];
        (surrounding.self_value, surrounding.self_type)
    }

    /// The version in force with `self` naming nothing, put in force by
    /// whoever stands in it (`Surroundings`).
    pub fn surrounding_with_no_self_value(&mut self) -> u32 {
        self.version_with(|surrounding| surrounding.self_value = None)
    }

    /// The member `self` names from here to the end of the statement in
    /// work, whose start names none again: what a definition names
    /// (`luminus_checker`, `definition.rs`). A walk that names another for
    /// its own extent is given `SelfValue`.
    pub fn name_self_value(&mut self, member: Option<Member>) {
        self.surrounding = self.version_with(|surrounding| surrounding.self_value = member);
    }

    /// The member `Self` names from here to the end of what puts back
    /// what the walk stands under around it, the walk elsewhere a `type`
    /// of a block is written in (`Surroundings`), or the start of the
    /// statement.
    pub fn name_self_type(&mut self, member: Option<Member>) {
        self.surrounding = self.version_with(|surrounding| surrounding.self_type = member);
    }

    /// How a local is written in a message.
    pub fn write_as(&mut self, local: Local, text: String) {
        self.as_written.insert(local, text);
    }

    /// The fields a binding that starts a constructor gave, in the cells
    /// of the shell `shell` (`luminus_checker`, `starts.rs`).
    pub fn started(&mut self, shell: Local, given: Vec<(u32, Local)>) {
        self.started.insert(shell, given);
    }

    /// The fields a binding that started a constructor gave, in the
    /// cells of the shell `shell` (`started`).
    pub fn started_in(&self, shell: Local) -> Option<&Vec<(u32, Local)>> {
        self.started.get(&shell)
    }
}

/// Every field is named in `mark`, with how it comes back (the module's
/// header, An attempt).
impl Part for Scope<'_> {
    type Mark = Mark;

    fn mark(&mut self) -> Mark {
        let Self {
            // Comes back to where it stood (`move_to`), its maps with it.
            entries,
            innermost: _,
            innermost_of: _,
            // Numberings, which no answer reads as made by the attempt.
            binders: _,
            surroundings: _,
            locals,
            changes,
            surrounding,
            as_written,
            started,
        } = self;
        Mark {
            here: entries.last().map(|entry| entry.binder),
            surrounding: *surrounding,
            locals: locals.mark(),
            changes: changes.mark(),
            as_written: as_written.mark(),
            started: started.mark(),
        }
    }

    fn keep(&mut self, mark: Mark) {
        self.locals.keep(mark.locals);
        self.changes.commit(mark.changes);
        self.as_written.keep(mark.as_written);
        self.started.keep(mark.started);
    }

    /// The scope as it stood, before the binders' records come back: what
    /// is left is left by the origins it was entered under.
    fn back(&mut self, mark: Mark) {
        self.as_written.back(mark.as_written);
        self.started.back(mark.started);
        self.move_to(mark.here);
        let (binders, entries, innermost_of) =
            (&mut self.binders, &mut self.entries, &mut self.innermost_of);
        self.changes.back(mark.changes, |change| match change {
            Change::Hides { binder, before } => binders[binder as usize].hides = before,
            Change::Origin {
                binder,
                at,
                local,
                origin,
                before,
                hidden_origin,
            } => {
                binders[binder as usize].origin = before;
                if let Some(entry) = entries.get_mut(at).filter(|entry| entry.binder == binder) {
                    match entry.hidden_origin {
                        Some(hidden) => innermost_of.insert(origin, hidden),
                        None => innermost_of.remove(&origin),
                    };
                    entry.hidden_origin = hidden_origin;
                    innermost_of.insert(local, at);
                }
            }
        });
        self.locals.back(mark.locals);
        self.surrounding = mark.surrounding;
    }
}

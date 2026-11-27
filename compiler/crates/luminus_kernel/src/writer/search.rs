//! What a search asks of the rules and no rule asks: what the path to
//! where a search stands used (`spent`, `opened_into_names`, `as_at`),
//! a token found where a binder left out was marked (`found_at`), and
//! whether a constructor fits a value before a split is written
//! (`probe`). Only a run that writes a block reaches them, by type: the
//! kernel's own run searches nothing.

use crate::rules::check::Check;
use crate::rules::count::Spot;
use crate::rules::count::{Event, Later, SubjectKind};
use crate::rules::run::Run;
use crate::rules::run::{Refusal, Wrong};
use crate::rules::value::{Environment, Local, Refinement, Value};
use luminus_terms::Unknown;

/// A constructor that fits a value, asked before a split is written
/// (`Check::probe`): new variables for its fields, and the refinement
/// to come back to.
#[must_use]
pub struct Probe<U> {
    pub fields: Vec<Value<U>>,
    before: Option<Refinement<U>>,
}

impl<'s, R: Run<'s, Unknown = Unknown>> Check<'s, R> {
    /// Reads the path where `later` stood while `read` runs: `spent` and
    /// `opened_into_names` answer of the uses before it, on the path to
    /// it, as a search answered later than where it stood asks. O(1).
    pub fn as_at<T>(&mut self, later: &Later<R::Unknown>, read: impl FnOnce(&mut Self) -> T) -> T {
        let Some((splice, _)) = later.splice else {
            return read(self);
        };
        let outer = self.count.reading_at.replace((splice, later.path));
        let answer = read(self);
        self.count.reading_at = outer;
        answer
    }

    /// The `match`es open on the path being read, and the event before
    /// which it ends.
    fn path_read(&self) -> (Option<u32>, &[(u32, Vec<u32>)]) {
        match self.count.reading_at {
            Some((splice, path)) => (
                Some(splice),
                self.count
                    .paths
                    .get(path as usize)
                    .map_or(&[][..], Vec::as_slice),
            ),
            None => (None, &self.count.open_branches),
        }
    }

    /// A token whoever searches found for a binder a call left out,
    /// where `later` marked the binder: `walk` walks the part found
    /// there, a local or a field of one, which is used there as a part
    /// written there would be. O(1) beside the walk.
    pub fn found_at<T>(
        &mut self,
        later: &Later<R::Unknown>,
        walk: impl FnOnce(&mut Self) -> T,
    ) -> T {
        self.resume(later, (), |check, ()| walk(check)).0
    }

    /// The event an event stands right after where the replay reads it:
    /// the one before it in its record, or, for the first event of a
    /// part walked apart or later, the one before the `Part` event that
    /// places the part. So the subjects around a use are read where the
    /// use is counted. None at the start of the log, and for a part not
    /// placed yet or placed nowhere. O(the walks apart the event begins).
    fn stands_after(&self, mut at: usize) -> Option<usize> {
        loop {
            match self.count.before[at] {
                u32::MAX => {
                    let record = self.count.owner[at];
                    at = self.count.placed_at(record)? as usize;
                }
                before => return Some(before as usize),
            }
        }
    }

    /// Whether a statement on the path to what is walked now opened
    /// `local` into names, one for each field: its fields are those
    /// names, and a search reads them and not the local. O(the uses of
    /// the local).
    #[must_use]
    pub fn opened_into_names(&self, local: Local<R::Unknown>) -> bool {
        let Some(uses) = self.count.uses.get(&local) else {
            return false;
        };
        let (until, open) = self.path_read();
        'uses: for &(event, stands) in uses.iter().rev() {
            if until.is_some_and(|until| event >= until) {
                continue;
            }
            for (_, branches) in open {
                if let Some(&current) = branches.last()
                    && branches.first().is_some_and(|&first| first <= stands)
                    && stands < current
                {
                    continue 'uses;
                }
            }
            if let Some(before) = self.stands_after(event as usize)
                && let Event::EnterSubject {
                    kind: SubjectKind::Opened { .. },
                    ..
                } = self.count.events[before]
            {
                return true;
            }
        }
        false
    }

    /// Where the path to what is walked now used `local`, or a part of
    /// it that holds the field path `path`: a use of the local, or of a
    /// field read of it on the way to the path, that stands on the path
    /// and not in an earlier branch of a `match` whose branches are still
    /// being walked. A use whose position the replay finds erased is
    /// taken as one too: what asks is a search, which the replay checks.
    /// O(the uses of the local, each the fields read of it).
    #[must_use]
    pub fn spent(&self, local: Local<R::Unknown>, path: &[u32]) -> Option<Spot> {
        self.spent_reading(local, path, true)
    }

    /// As `spent`, read off the count: the engine reads on to where the
    /// search stands, and the slot of the path says what a use there
    /// would come after (`replay/ahead.rs`).
    ///
    /// # Errors
    ///
    /// The unknown the count waits on there.
    pub fn spent_ahead(
        &mut self,
        local: Local<R::Unknown>,
        path: &[u32],
    ) -> Result<Option<Spot>, Refusal<R::Unknown>> {
        let until = self.until();
        self.used_ahead(until, local, path)
    }

    /// As `opened_into_names`, read off the count: how far along `path`
    /// of `local` the first record a pattern opened into names stands. A
    /// token at the path is held by those names where it stands before
    /// the end, and is that record where it stands at the end.
    ///
    /// # Errors
    ///
    /// The unknown the count waits on there.
    pub fn opened_ahead_at(
        &mut self,
        local: Local<R::Unknown>,
        path: &[u32],
    ) -> Result<Option<usize>, Refusal<R::Unknown>> {
        let until = self.until();
        self.opened_ahead(until, local, path)
    }

    /// Where a reading of the count stops: where the walk stands, or
    /// where the part walked later that `as_at` reads at stands.
    fn until(&self) -> crate::rules::replay::Until {
        match self.count.reading_at {
            Some((splice, _)) => match self.count.events[splice as usize] {
                Event::Part { record, .. } => crate::rules::replay::Until::Later(record),
                _ => crate::rules::replay::Until::Here,
            },
            None => crate::rules::replay::Until::Here,
        }
    }

    /// As `spent`, of a use that read a field of the local on the way:
    /// the field at `path` of a record a statement opened is the name it
    /// gave the field, and a use of the record whole is the opening's.
    #[must_use]
    pub fn spent_through_field(&self, local: Local<R::Unknown>, path: &[u32]) -> Option<Spot> {
        self.spent_reading(local, path, false)
    }

    /// A field a pattern binds out of a value is used too by a use of that
    /// value through the field, since the pattern bound it: `b.one` in
    /// the branch `.Some(one)` of a `match` on `b` uses `one`, as the
    /// replay sends it there (`replay.rs`, `through_refined`). A loop up
    /// the values each field is out of, O(those values) beside the uses.
    fn spent_reading(&self, local: Local<R::Unknown>, path: &[u32], whole: bool) -> Option<Spot> {
        let (mut local, mut path, mut after) = (local, path.to_vec(), None);
        loop {
            if let Some(place) = self.spent_after(local, &path, whole, after) {
                return Some(place);
            }
            let &(of, field, bound) = self.count.fields_out_of.get(&local)?;
            path.insert(0, field);
            (local, after) = (of, Some(bound));
        }
    }

    /// As `spent_reading`, of the uses of the local itself, those after
    /// the event `after` alone where it is given.
    fn spent_after(
        &self,
        local: Local<R::Unknown>,
        path: &[u32],
        whole: bool,
        after: Option<u32>,
    ) -> Option<Spot> {
        let uses = self.count.uses.get(&local)?;
        let (until, open) = self.path_read();
        'uses: for &(event, stands) in uses.iter().rev() {
            if until.is_some_and(|until| event >= until)
                || after.is_some_and(|after| event <= after)
            {
                continue;
            }
            for (_, branches) in open {
                if let Some(&current) = branches.last()
                    && branches.first().is_some_and(|&first| first <= stands)
                    && stands < current
                {
                    continue 'uses;
                }
            }
            let Some(&Event::Use { place, .. }) = self.count.events.get(event as usize) else {
                continue;
            };
            // The fields read of it, the first read first: the subjects
            // around the use, innermost first. A use that begins the walk
            // of a part walked apart stands where its splice does.
            let mut read = Vec::new();
            let mut at = event as usize;
            while let Some(before) = self.stands_after(at) {
                match self.count.events[before] {
                    Event::EnterSubject {
                        kind: SubjectKind::Project { field, .. },
                        ..
                    } => read.push(field),
                    // A record a pattern opens is not used: its names are.
                    Event::EnterSubject {
                        kind: SubjectKind::Opened { .. },
                        ..
                    } => continue 'uses,
                    _ => break,
                }
                at = before;
            }
            if (whole || !read.is_empty())
                && read.iter().zip(path).all(|(one, other)| one == other)
                && read.len() <= path.len()
            {
                return Some(place);
            }
        }
        None
    }

    /// What a driver asks of a split before it writes one: whether the
    /// constructor of a number fits a value of a type, by the unification
    /// of its indices and of the value with the constructor, as the rule
    /// of a `match` asks it. Where it fits, the answer holds new
    /// variables for its fields, and what the unification defined stays
    /// in force, so that a split under it is asked under it, until the
    /// driver gives the probe back (`unprobe`). Nothing is logged and
    /// nothing is written: the rows of a `match` count the leaves each row
    /// reaches this way before they are written (`rows.rs`). O(one
    /// unification).
    ///
    /// # Errors
    ///
    /// `NotAnInductive`, and the unknown an index waits on.
    pub fn probe(
        &mut self,
        type_: Value<R::Unknown>,
        value: Value<R::Unknown>,
        number: u32,
        environment: Environment,
    ) -> Result<Option<Probe<R::Unknown>>, Refusal<R::Unknown>> {
        let Value::Rigid(rigid) = self.weak_head(type_)? else {
            return Err(Wrong::NotAnInductive.into());
        };
        let former = self.state.region.rigids[rigid.0];
        let Some(constructor) =
            self.state
                .constructor_mention(&self.work, former.mention, number as usize)
        else {
            return Err(Wrong::BranchCount.into());
        };
        let before = self.state.region.refined();
        match self.fit::<Refusal<R::Unknown>>(former, constructor, type_, value, environment) {
            Ok(Some(fitted)) => Ok(Some(Probe {
                fields: fitted
                    .constructed
                    .fields
                    .iter()
                    .map(|(field, _)| *field)
                    .collect(),
                before,
            })),
            Ok(None) => {
                self.state.region.restore(before);
                Ok(None)
            }
            Err(refusal) => {
                self.state.region.restore(before);
                Err(refusal)
            }
        }
    }

    /// Ends what a probe defined.
    pub fn unprobe(&mut self, probe: Probe<R::Unknown>) {
        self.state.region.restore(probe.before);
    }
}

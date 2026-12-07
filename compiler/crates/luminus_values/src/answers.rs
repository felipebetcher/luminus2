//! The answers a check keeps, each with what it read that may change.
//!
//! An answer found once is read again where the same question comes
//! back: two values found equal, the type of a term, the type of a value
//! that waits, what an elimination gives through a spine, that a value
//! waits, what the walk of a type found, what a call of a declared member
//! computed to. Three things it read may change while the check goes on,
//! and the region notes each where it is read, in one place (`readings.rs`,
//! Readings):
//!
//! - **a refinement**: a variable a branch defined, which is no longer
//!   defined when the branch ends;
//! - **an unknown not solved**, which whoever runs the rules may solve;
//! - **the position**: a member of the block in work, whose declaration,
//!   and whether it unfolds, depend on where in the block the rules stand
//!   (`Check::position_moved`).
//!
//! What an answer read is a `Reads`, which only the region makes, from
//! where the reading of the answer began (`Readings::reads_since`). An
//! answer is kept only through `Answers::keep`, which takes one: a memo
//! cannot keep an answer without saying what it read, as a cell of a
//! neutral is written only through `Region::keep_step` with its `Since`.
//! It lives as long as what it read holds:
//!
//! - one that read nothing that may change lasts the check, and goes only
//!   where an attempt given up takes back what was kept since its mark;
//! - one that read a refinement lives in that refinement, the innermost
//!   in force it read and not the one in force where it was found, and
//!   goes when that refinement ends;
//! - one that read the position goes when the position moves;
//! - one that read what is no final answer is not kept at all: a fact
//!   of the block in work that is only the least so far, which rises as
//!   the block goes on with nothing to tell the memo, or a premise taken
//!   to hold (`readings.rs`, `RestedOn::NotFinal`);
//! - one that read an unknown not solved hangs on it: it is read only
//!   while each such unknown is not solved, and is dropped where it is
//!   asked once one is (`get`), as Agda reads the blocker of a
//!   constraint again before it trusts it. Solving an unknown drops the
//!   answers that read it and no others.
//!
//! What may change matters to an answer by its kind, which each memo
//! states by its type (`Lasting`), so that a new memo cannot leave the
//! question out:
//!
//! - a **stable** answer stays true when more is known: an unknown
//!   solved, a variable defined by a refinement, a definition that
//!   unfolds. Conversion, typing and evaluation are closed under
//!   substitution, so two values found equal, a type found and a value
//!   an elimination gives stay so. Such an answer goes only where less is
//!   known than where it was found: a refinement it read ends, the
//!   position moves, an attempt is given up. The unknowns it met do not
//!   bound it;
//! - a **waiting** answer may change when more is known: a value found to
//!   wait may open once what it waits on is solved or defined, and the
//!   class of a type that waits may compute further. Such an answer also
//!   hangs on each unknown it met, and is not read under a refinement
//!   that came into force after it was found: it may have read that a
//!   variable has no value, which that refinement gives it. The region
//!   does not note every read of a variable with no value, so a
//!   refinement that came in later hides every waiting answer found
//!   before it, as long as it is in force.
//!
//! One rule of computation is not closed under substitution: a call does
//! not unfold where an argument at its list is a piece, a projection or an
//! application of a variable (`language/syntax.md`, When a definition
//! unfolds), so a call that unfolds at a variable with no value does not
//! where a refinement makes that variable a piece. The region notes where
//! an opening went past such a variable (`Readings::passed_a_variable`), and
//! a stable answer that read one is not read under a refinement that came
//! into force after it, as a waiting answer is not.
//!
//! An answer read again tells the reading in work what it rested on
//! (`Readings::answer`): the refinement it lives in, the position, and,
//! for a waiting answer, the unknowns it hangs on. So an answer found
//! from kept answers rests on what they rested on, and a reading nested
//! in another needs no saving.
//!
//! An answer is kept where finding it cost more than a lookup: a pair
//! decided in its own turn is not (`luminus_rules_conversion`, `machine.rs`), a walk answered at the
//! leaf of a type is, since its leaf costs more than the lookup. The keys
//! of the pairs, the types and the walks name values made outside a run of
//! the machine, which no collection moves; those of `through` and `stuck`
//! may name what a run made, and go with it where a collection drops it
//! (`collect.rs`).
//!
//! Each memo has its switch in `Shortcuts`: with it off, nothing kept is
//! read again, which changes no answer.
//!
//! Cost: a lookup and a keep are O(1) expected, besides the unknowns a
//! waiting answer hangs on, almost always none; ending a refinement is
//! O(the answers that lived in it), moving the position O(the answers
//! that read it), and a rollback O(the answers kept since its mark).
//! Space: one entry for each answer, a word for each in a list of what
//! it lives in, and the unknowns waiting answers hang on.

use luminus_terms::Unknown;
use std::hash::Hash;
use std::marker::PhantomData;

use luminus_structures::Map;

use crate::value::{Neutral, Refinement, Value};

/// What may change matters to an answer by its kind (the top of the
/// module).
pub trait Lasting {
    /// Whether more knowledge may change the answer.
    const WAITING: bool;
}

/// An answer that stays true when more is known.
pub struct Stable;

impl Lasting for Stable {
    const WAITING: bool = false;
}

/// An answer that more knowledge may change.
pub struct Waiting;

impl Lasting for Waiting {
    const WAITING: bool = true;
}

/// The answers of a question that reads no assumption of a reading
/// around it, kept by `Answers::keep`.
pub trait Acyclic: Lasting {}

impl Acyclic for Stable {}
impl Acyclic for Waiting {}

/// An answer of a reading that may meet itself again and answer by an
/// assumption (`luminus_structures`, `heads.rs`), lasting as `L` says:
/// kept only once it settled, by `Answers::keep_settled`.
pub struct Cyclic<L>(PhantomData<L>);

impl<L: Lasting> Lasting for Cyclic<L> {
    const WAITING: bool = L::WAITING;
}

/// What a reading read that may change, from where it began to where the
/// answer is kept. Only the region makes one (`Readings::reads_since`).
pub struct Reads {
    /// The innermost refinement in force it read, with its depth among
    /// those in force.
    pub(crate) under: Option<(usize, Refinement)>,
    /// It read a member of the block in work.
    pub(crate) positional: bool,
    /// It went past a variable with no value (`Readings::passed_a_variable`).
    pub(crate) passed: bool,
    /// The unknowns it met that are not solved.
    pub(crate) unknowns: Vec<Unknown>,
    /// It read what is no final answer (`readings.rs`, `RestedOn::NotFinal`).
    pub(crate) not_final: bool,
}

impl Reads {
    /// Adds an unknown the answer waits on beside those it met: the head
    /// of a value found to wait, which no read noted (`Readings::met`).
    #[inline]
    pub(crate) fn wait_on(&mut self, unknown: Unknown) {
        if !self.unknowns.contains(&unknown) {
            self.unknowns.push(unknown);
        }
    }
}

/// An answer found kept, and what it rested on, which the reading in
/// work is told before it has the answer (`Readings::answer`).
#[must_use]
pub struct Kept<V> {
    pub(crate) answer: V,
    pub(crate) under: Option<Refinement>,
    pub(crate) positional: bool,
    pub(crate) passed: bool,
    pub(crate) unknowns: Vec<Unknown>,
}

impl<V: Copy> Kept<V> {
    /// The answer kept.
    #[inline]
    pub fn answer(&self) -> V {
        self.answer
    }
}

/// Where a memo stood, to come back to (`Region::checkpoint`): moved
/// into the one `truncate` that comes back to it, or dropped where what
/// was kept since stays.
#[must_use]
pub struct AnswersMark {
    order: u32,
    unknowns: u32,
}

struct Entry<V> {
    answer: V,
    /// Its place in `order`.
    at: u32,
    /// The refinement it lives in, and its depth among those in force.
    under: Option<(u32, Refinement)>,
    positional: bool,
    /// It went past a variable with no value: as a waiting answer, it is
    /// not read under a refinement that came into force after it.
    passed: bool,
    /// The range of `unknowns` it hangs on.
    unknowns: (u32, u32),
}

/// The answers of one kind of question (the top of the module).
pub struct Answers<K, V, L> {
    entries: Map<K, Entry<V>>,
    /// Each key in the order kept; a key kept again stands at its later
    /// place, and its earlier place is left.
    order: Vec<K>,
    /// For each refinement in force, outermost first, the places of the
    /// answers that live in it.
    living: Vec<Vec<u32>>,
    /// For each refinement in force, how many answers were kept when it
    /// came into force: a waiting answer kept before the innermost is not
    /// read under it.
    floors: Vec<u32>,
    /// The places of the answers that read the position.
    positional: Vec<u32>,
    /// The unknowns waiting answers hang on.
    unknowns: Vec<Unknown>,
    lasting: PhantomData<L>,
}

/// The answers kept since a mark go where it is taken back (`truncate`);
/// kept, they stay.
impl<K: Copy + Eq + Hash, V: Copy, L: Lasting> luminus_structures::Part for Answers<K, V, L> {
    type Mark = AnswersMark;

    fn mark(&mut self) -> AnswersMark {
        Answers::mark(self)
    }

    fn keep(&mut self, _: AnswersMark) {}

    fn back(&mut self, mark: AnswersMark) {
        self.truncate(mark);
    }
}

impl<K: Copy + Eq + Hash, V: Copy, L: Lasting> Default for Answers<K, V, L> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K: Copy + Eq + Hash, V: Copy, L: Acyclic> Answers<K, V, L> {
    /// Keeps an answer with what it read (`keep_read`).
    #[inline]
    pub fn keep(&mut self, key: K, answer: V, reads: Option<Reads>) {
        self.keep_read(key, answer, reads);
    }
}

impl<K: Copy + Eq + Hash, V: Copy, L: Lasting> Answers<K, V, Cyclic<L>> {
    /// Keeps an answer that settled with what it read (`keep_read`).
    #[inline]
    pub fn keep_settled(
        &mut self,
        key: K,
        answer: V,
        reads: Option<Reads>,
        _: luminus_structures::Settled,
    ) {
        self.keep_read(key, answer, reads);
    }
}

impl<K: Copy + Eq + Hash, V: Copy, L: Lasting> Answers<K, V, L> {
    pub fn new() -> Self {
        Self {
            entries: Map::default(),
            order: Vec::new(),
            living: Vec::new(),
            floors: Vec::new(),
            positional: Vec::new(),
            unknowns: Vec::new(),
            lasting: PhantomData,
        }
    }

    /// The answer kept for a key, where what it read still holds:
    /// `unsolved` says whether an unknown is still not solved. An answer
    /// that hangs on one solved since is dropped. O(1), besides the
    /// unknowns it hangs on.
    #[inline]
    pub fn get(&mut self, key: K, unsolved: impl Fn(Unknown) -> bool) -> Option<Kept<V>> {
        let entry = self.entries.get(&key)?;
        if (L::WAITING || entry.passed) && self.floors.last().is_some_and(|&floor| entry.at < floor)
        {
            return None;
        }
        let (from, to) = entry.unknowns;
        let unknowns = &self.unknowns[from as usize..to as usize];
        if !unknowns.iter().all(|&unknown| unsolved(unknown)) {
            self.entries.remove(&key);
            return None;
        }
        Some(Kept {
            answer: entry.answer,
            under: entry.under.map(|(_, refinement)| refinement),
            positional: entry.positional,
            passed: entry.passed,
            unknowns: unknowns.to_vec(),
        })
    }

    /// Whether an answer is kept for a key, whatever it rests on: for a
    /// collection, which is told what a kept answer names.
    #[inline]
    pub(crate) fn holds(&self, key: K) -> Option<V> {
        self.entries.get(&key).map(|entry| entry.answer)
    }

    /// Keeps an answer with what it read, over any kept for its key: the
    /// one way an answer is kept, which `keep` and `keep_settled` ask by
    /// the kind of the memo. One that read a refinement no longer in
    /// force is not, since it holds nowhere from here on.
    fn keep_read(&mut self, key: K, answer: V, reads: Option<Reads>) {
        let Some(reads) = reads else {
            return;
        };
        // No final answer: it is not kept, and so a hit never passes on
        // what made it not final.
        if reads.not_final {
            return;
        }
        let from = self.unknowns.len() as u32;
        if L::WAITING {
            self.unknowns.extend(reads.unknowns);
        }
        let unknowns = (from, self.unknowns.len() as u32);
        let under = reads
            .under
            .map(|(depth, refinement)| (depth as u32, refinement));
        self.place(
            key,
            answer,
            under,
            (reads.positional, reads.passed),
            unknowns,
        );
    }

    fn place(
        &mut self,
        key: K,
        answer: V,
        under: Option<(u32, Refinement)>,
        (positional, passed): (bool, bool),
        unknowns: (u32, u32),
    ) {
        let at = self.order.len() as u32;
        self.order.push(key);
        if let Some((depth, _)) = under {
            self.living[depth as usize].push(at);
        }
        if positional {
            self.positional.push(at);
        }
        self.entries.insert(
            key,
            Entry {
                answer,
                at,
                under,
                positional,
                passed,
                unknowns,
            },
        );
    }

    /// Drops the answer kept at a place, if it is still the one there.
    fn drop_at(&mut self, at: u32) {
        let key = self.order[at as usize];
        if self.entries.get(&key).is_some_and(|entry| entry.at == at) {
            self.entries.remove(&key);
        }
    }

    /// A refinement comes into force. O(1).
    #[inline]
    pub fn enter(&mut self) {
        self.living.push(Vec::new());
        self.floors.push(self.order.len() as u32);
    }

    /// The innermost refinement in force ends: the answers that live in
    /// it go. O(those answers).
    #[inline]
    pub fn lift(&mut self) {
        let living = self.living.pop().unwrap_or_default();
        self.floors.pop();
        // The places stay in the order, so that a mark taken before keeps
        // naming what was kept after it.
        for at in living {
            self.drop_at(at);
        }
    }

    /// The position moves: the answers that read it go. O(those answers).
    #[inline]
    pub fn forget_positional(&mut self) {
        for at in std::mem::take(&mut self.positional) {
            self.drop_at(at);
        }
    }

    /// How many answers were kept, the earlier places of a key kept
    /// again included.
    pub(crate) fn len(&self) -> usize {
        self.order.len()
    }

    #[inline]
    pub fn mark(&self) -> AnswersMark {
        AnswersMark {
            order: self.order.len() as u32,
            unknowns: self.unknowns.len() as u32,
        }
    }

    /// Drops every answer kept since a mark. O(those answers).
    #[inline]
    pub fn truncate(&mut self, mark: AnswersMark) {
        let length = mark.order.min(self.order.len() as u32);
        for at in length..self.order.len() as u32 {
            self.drop_at(at);
        }
        self.order.truncate(length as usize);
        self.unknowns.truncate(mark.unknowns as usize);
        self.prune(length);
    }

    /// Takes out of the lists the places from `length` on, and brings
    /// each floor down to the answers that are left.
    fn prune(&mut self, length: u32) {
        for living in &mut self.living {
            while living.last().is_some_and(|&at| at >= length) {
                living.pop();
            }
        }
        while self.positional.last().is_some_and(|&at| at >= length) {
            self.positional.pop();
        }
        for floor in &mut self.floors {
            *floor = (*floor).min(length);
        }
    }

    /// Drops every answer, with the refinements in force.
    #[inline]
    pub(crate) fn clear(&mut self) {
        self.entries.clear();
        self.order.clear();
        self.living.clear();
        self.floors.clear();
        self.positional.clear();
        self.unknowns.clear();
    }

    /// The keys kept from place `length` on that still hold their
    /// answer, with the answer.
    #[inline]
    pub(crate) fn since(&self, length: usize) -> impl Iterator<Item = (K, V)> + '_ {
        self.order[length.min(self.order.len())..]
            .iter()
            .enumerate()
            .filter_map(move |(offset, key)| {
                let entry = self.entries.get(key)?;
                (entry.at as usize == length + offset).then_some((*key, entry.answer))
            })
    }

    /// Asks again about every answer kept from place `length` on, in
    /// their order, as a collection renames or drops what the keys name:
    /// `kept` gives the key and the answer to keep in its place, or none
    /// to drop it. What each read stays as it was. O(those answers).
    pub(crate) fn keep_since(
        &mut self,
        length: usize,
        mut kept: impl FnMut(K, V) -> Option<(K, V)>,
    ) {
        let length = length.min(self.order.len());
        let tail: Vec<K> = self.order.drain(length..).collect();
        let mut back = Vec::with_capacity(tail.len());
        for (offset, key) in tail.into_iter().enumerate() {
            if self
                .entries
                .get(&key)
                .is_some_and(|entry| entry.at as usize == length + offset)
                && let Some(entry) = self.entries.remove(&key)
                && let Some((key, answer)) = kept(key, entry.answer)
            {
                back.push((
                    key,
                    answer,
                    entry.under,
                    (entry.positional, entry.passed),
                    entry.unknowns,
                ));
            }
        }
        // A collection runs inside a run of the machine, which makes no
        // refinement: every floor is below what the run kept, so what
        // comes back is read where it was.
        self.prune(length as u32);
        for (key, answer, under, read, unknowns) in back {
            self.place(key, answer, under, read, unknowns);
        }
    }
}

luminus_structures::parts! {
    /// The answers evaluation keeps of the neutrals of the region. Both
    /// follow the refinements in force and the position (`enter`, `lift`,
    /// `forget_positional`), and name what a run made, so a collection
    /// asks again about those kept during the run (`keep_young`).
    pub(crate) struct KeptAnswers, pub(crate) KeptAnswersMark {
        /// For a neutral that eliminates an elimination, its elimination
        /// on the weak head of what it eliminates (`machine.rs`, `Weak`),
        /// where no cell keeps it: it read what a refinement gave, or is a
        /// neutral.
        through: Answers<Neutral, Value, Stable>,
        /// The neutrals found to open no further, so that a spine that
        /// waits is told to wait in O(1) while nothing it read changed.
        /// The answer says that no rule that compares opens it either, a
        /// cast, a `match` on a proof or a rule of computation
        /// (`luminus_rules_conversion`, `opened.rs`); a neutral kept with no
        /// says only that evaluation does not open it (`opening.rs`,
        /// `towards_weak_head`).
        stuck: Answers<Neutral, bool, Waiting>,
    }
}

/// How many answers of each kind were kept when the run of the machine
/// in work began (`collect.rs`, `Young`).
#[derive(Clone, Copy, Debug)]
pub(crate) struct YoungAnswers {
    through: usize,
    stuck: usize,
}

impl KeptAnswers {
    pub(crate) fn new() -> Self {
        Self {
            through: Answers::new(),
            stuck: Answers::new(),
        }
    }

    /// Drops every answer. O(what was kept).
    pub(crate) fn clear(&mut self) {
        let Self { through, stuck } = self;
        through.clear();
        stuck.clear();
    }

    /// What an elimination gives through a spine, where it is kept and
    /// read nothing that changed since. O(1) expected.
    #[inline]
    pub(crate) fn through(
        &mut self,
        neutral: Neutral,
        unsolved: impl Fn(Unknown) -> bool,
    ) -> Option<Kept<Value>> {
        self.through.get(neutral, unsolved)
    }

    /// Keeps what an elimination gives through a spine, with what it
    /// read. O(1) expected.
    #[inline]
    pub(crate) fn keep_through(&mut self, neutral: Neutral, value: Value, reads: Option<Reads>) {
        self.through.keep(neutral, value, reads);
    }

    /// Whether a neutral is kept as waiting, and whether every rule that
    /// compares found it so. O(1) expected.
    #[inline]
    pub(crate) fn stuck(
        &mut self,
        neutral: Neutral,
        unsolved: impl Fn(Unknown) -> bool,
    ) -> Option<Kept<bool>> {
        self.stuck.get(neutral, unsolved)
    }

    /// Keeps that a neutral waits, with what it read. O(1) expected.
    #[inline]
    pub(crate) fn keep_stuck(&mut self, neutral: Neutral, compared: bool, reads: Option<Reads>) {
        self.stuck.keep(neutral, compared, reads);
    }

    /// A refinement came into force.
    #[inline]
    pub(crate) fn enter(&mut self) {
        let Self { through, stuck } = self;
        through.enter();
        stuck.enter();
    }

    /// The innermost refinement in force ended: the answers that live in
    /// it go.
    #[inline]
    pub(crate) fn lift(&mut self) {
        let Self { through, stuck } = self;
        through.lift();
        stuck.lift();
    }

    /// The position moved: the answers that read it go.
    #[inline]
    pub(crate) fn forget_positional(&mut self) {
        let Self { through, stuck } = self;
        through.forget_positional();
        stuck.forget_positional();
    }

    /// The bytes the answers hold, about. O(1).
    pub(crate) fn bytes(&self) -> usize {
        (self.through.len() + self.stuck.len()) * 32
    }

    /// Where the answers stand as a run of the machine begins.
    pub(crate) fn young(&self) -> YoungAnswers {
        YoungAnswers {
            through: self.through.len(),
            stuck: self.stuck.len(),
        }
    }

    /// Whether an answer was kept through a neutral since the run began.
    pub(crate) fn kept_through_since(&self, young: YoungAnswers) -> bool {
        self.through.len() > young.through
    }

    /// The answer kept through a neutral, whatever it rests on: for a
    /// collection, which is told what a kept answer names.
    #[inline]
    pub(crate) fn holds_through(&self, neutral: Neutral) -> Option<Value> {
        self.through.holds(neutral)
    }

    /// The answers kept through a neutral since the run began, with
    /// the neutral.
    pub(crate) fn through_since(
        &self,
        young: YoungAnswers,
    ) -> impl Iterator<Item = (Neutral, Value)> + '_ {
        self.through.since(young.through)
    }

    /// Asks again about every answer kept since the run began, as a
    /// collection renames or drops the neutrals they name (`keep_since`).
    pub(crate) fn keep_young(
        &mut self,
        young: YoungAnswers,
        through: impl FnMut(Neutral, Value) -> Option<(Neutral, Value)>,
        mut stuck: impl FnMut(Neutral) -> Option<Neutral>,
    ) {
        self.through.keep_since(young.through, through);
        self.stuck.keep_since(young.stuck, |neutral, found| {
            stuck(neutral).map(|neutral| (neutral, found))
        });
    }
}

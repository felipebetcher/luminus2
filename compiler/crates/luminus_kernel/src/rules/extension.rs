//! The door between the engine and the rules of the kernel.
//!
//! The engine walks terms and values and knows no construct: at each
//! node it asks the table of the rules (`law`) for the rule of what it
//! reads, and runs it. A construct, as tuples are, or a subject beside
//! the calculus, as memory is, is an `Extension`: a table of its rules,
//! each under what it is about (the form of a term, the known name a
//! call is of, the shape of two values) and with a name. So what the
//! kernel knows is the rules of that one table, and `luminus rules`
//! lists them.
//!
//! The table is made when the compiler is built (`Extension::RULES` is
//! a constant). Two rules about one thing, and a form with no rule that
//! evaluates it or none that types it, are errors of that build: no run
//! meets either. A rule is found by an index, O(1), and costs one call
//! through a pointer.

use luminus_terms::{KnownKind, Tag, Term};

use crate::rules::check::Check;
use crate::rules::convert::{Compared, Mode, Next};
use crate::rules::door::Door;
use crate::rules::evaluate::{Control, State};
use crate::rules::run::{Refusal, Run, Wrong};
use crate::rules::told::{Calling, Moment, Told};
use crate::rules::typed::Typed;
use crate::rules::typing::Telescope;
use crate::rules::value::{
    Arguments, ClosureNode, Elimination, EliminationKind, Environment, NeutralNode, RigidNode,
    Value, ValueKind,
};

/// What a rule of typing answers.
pub(crate) type Rule<'s, T, R> = Result<T, Refusal<<R as Run<'s>>::Unknown>>;

/// One step of a term of a form: its value, or what it waits for pushed
/// and the term to go on with.
pub(crate) type Evaluates<'s, R> = fn(
    &mut State<'s, <R as Run<'s>>::Unknown>,
    &R,
    ClosureNode,
) -> Result<Control<<R as Run<'s>>::Unknown>, Wrong>;

/// What an elimination does to the value it waited for: what the
/// machine does next.
pub(crate) type Eliminates<'s, R> = fn(
    &mut State<'s, <R as Run<'s>>::Unknown>,
    &R,
    Value<<R as Run<'s>>::Unknown>,
    Elimination,
) -> Result<Control<<R as Run<'s>>::Unknown>, Wrong>;

/// The type found for a finished term of a form.
pub(crate) type Types<'s, R> =
    fn(&mut Door<'_, 's, R>, Term, Environment) -> Rule<'s, Typed<<R as Run<'s>>::Unknown>, R>;

/// A finished term of a form against the type expected of it.
pub(crate) type Checks<'s, R> = fn(
    &mut Door<'_, 's, R>,
    Term,
    Environment,
    Value<<R as Run<'s>>::Unknown>,
) -> Rule<'s, Typed<<R as Run<'s>>::Unknown>, R>;

/// The term whose having a type of its own decides whether a term has
/// one: none where it has none.
pub(crate) type Alone<'s, R> = fn(&<R as Run<'s>>::Root, Term) -> Option<Term>;

/// How a finished term of a form is typed.
pub(crate) enum Typing<'s, R: Run<'s>> {
    /// Its type is found.
    Found(Types<'s, R>),
    /// It has no type of its own: it is checked against the type
    /// expected of it, and refused with `otherwise` where none is.
    Against {
        checks: Checks<'s, R>,
        otherwise: Wrong,
    },
    /// It is checked against the type expected of it where one is, and
    /// its type is found otherwise, where `alone` says it has one.
    Either {
        types: Types<'s, R>,
        checks: Checks<'s, R>,
        alone: Alone<'s, R>,
    },
}

impl<'s, R: Run<'s>> Clone for Typing<'s, R> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<'s, R: Run<'s>> Copy for Typing<'s, R> {}

/// What a call of a declared function with no body computes to, where
/// it computes.
pub(crate) type Computes<'s, R> = fn(
    &mut Door<'_, 's, R>,
    RigidNode,
    &[Arguments],
) -> Result<Option<Value<<R as Run<'s>>::Unknown>>, Wrong>;

/// The type of a call of a declared function, otherwise than by the
/// result of its function type.
pub(crate) type CallType<'s, R> = fn(
    &mut Door<'_, 's, R>,
    Value<<R as Run<'s>>::Unknown>,
    &Telescope,
) -> Rule<'s, Value<<R as Run<'s>>::Unknown>, R>;

/// Whether two values at their weak heads, of one shape, are the same,
/// or the first fits where the second is expected where `fit` says so.
pub(crate) type Same<'s, R> = fn(
    &mut Door<'_, 's, R>,
    Value<<R as Run<'s>>::Unknown>,
    Value<<R as Run<'s>>::Unknown>,
    Mode,
    bool,
) -> Result<Next<<R as Run<'s>>::Unknown>, Wrong>;

/// A value of a type seen at another type, by the heads of the two
/// types: the value at the second, or none where the two types of
/// those heads give no way.
pub(crate) type Sees<'s, R> = fn(
    &mut Door<'_, 's, R>,
    Value<<R as Run<'s>>::Unknown>,
    Value<<R as Run<'s>>::Unknown>,
    Value<<R as Run<'s>>::Unknown>,
) -> Result<Option<Value<<R as Run<'s>>::Unknown>>, Wrong>;

/// The fields of a type, where it is a record: what a rule that reads
/// a value field by field asks of its type, whatever made the type.
pub(crate) type Fields<'s, R> = fn(
    &mut Door<'_, 's, R>,
    Value<<R as Run<'s>>::Unknown>,
) -> Result<Option<crate::rules::typing::Record>, Wrong>;

/// Whether what eliminates two values that wait is the same, where
/// the two eliminations are of one kind: the last step of comparing
/// two spines.
pub(crate) type SameSpine<'s, R> =
    fn(
        &mut Door<'_, 's, R>,
        NeutralNode<<R as Run<'s>>::Unknown>,
        NeutralNode<<R as Run<'s>>::Unknown>,
        Mode,
    ) -> Result<crate::rules::run::Conversion<<R as Run<'s>>::Unknown>, Wrong>;

/// What an analysis does at a moment of a call (`told.rs`).
pub(crate) type Listens<'s, R> = fn(
    &mut Door<'_, 's, R>,
    &mut Calling<<R as Run<'s>>::Unknown, <R as Run<'s>>::Place>,
    &Moment<'_, <R as Run<'s>>::Unknown>,
) -> Rule<'s, (), R>;

/// How many analyses may listen to one moment: one more refuses the
/// build.
const LISTENERS: usize = 4;

/// How two eliminations of one kind are compared.
pub(crate) struct Spine<'s, R: Run<'s>> {
    /// Whether what the two wait on is compared as two values, so that
    /// two proofs are one whatever their heads; otherwise the two are
    /// of one head, compared from the head outward.
    pub(crate) by_value: bool,
    pub(crate) rule: SameSpine<'s, R>,
}

impl<'s, R: Run<'s>> Clone for Spine<'s, R> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<'s, R: Run<'s>> Copy for Spine<'s, R> {}

/// A rule in the table: whose it is, what it is about, its name, and
/// what runs.
#[derive(Clone, Copy)]
pub(crate) struct Slot<K, F> {
    extension: &'static str,
    about: K,
    name: &'static str,
    rule: F,
}

/// The rules of one kind, each at the number of what it is about.
type Slots<K, F, const N: usize> = [Option<Slot<K, F>>; N];

/// The rules of both, where no two are about one thing.
const fn joined<K: Copy, F: Copy, const N: usize>(
    mut left: Slots<K, F, N>,
    right: Slots<K, F, N>,
) -> Slots<K, F, N> {
    let mut at = 0;
    while at < N {
        if let Some(rule) = right[at] {
            if left[at].is_some() {
                panic!("{}", rule.name);
            }
            left[at] = Some(rule);
        }
        at += 1;
    }
    left
}

/// The rules of one kind about two things, each at the numbers of the
/// two: a rule of a meeting of two constructs is found as the rule of
/// one is, and two about one pair refuse the build.
type Pairs<K, F, const N: usize> = [[Option<Slot<(K, K), F>>; N]; N];

/// The rules of both, where no two are about one pair.
const fn joined_pairs<K: Copy, F: Copy, const N: usize>(
    mut left: Pairs<K, F, N>,
    right: Pairs<K, F, N>,
) -> Pairs<K, F, N> {
    let mut first = 0;
    while first < N {
        let mut second = 0;
        while second < N {
            if let Some(rule) = right[first][second] {
                if left[first][second].is_some() {
                    panic!("{}", rule.name);
                }
                left[first][second] = Some(rule);
            }
            second += 1;
        }
        first += 1;
    }
    left
}

/// The one rule of a kind, about the thing of a number.
const fn one<K: Copy, F: Copy, const N: usize>(
    extension: &'static str,
    about: K,
    at: usize,
    name: &'static str,
    rule: F,
) -> Slots<K, F, N> {
    let mut slots = [None; N];
    slots[at] = Some(Slot {
        extension,
        about,
        name,
        rule,
    });
    slots
}

/// The rules of an extension, or of several: each kind of rule by what
/// a rule of it is about.
pub(crate) struct Table<'s, R: Run<'s>> {
    extension: &'static str,
    evaluates: Slots<Tag, Evaluates<'s, R>, { Tag::COUNT }>,
    eliminates: Slots<EliminationKind, Eliminates<'s, R>, { EliminationKind::COUNT }>,
    typing: Slots<Tag, Typing<'s, R>, { Tag::COUNT }>,
    computes: Slots<KnownKind, Computes<'s, R>, { KnownKind::COUNT }>,
    call_type: Slots<KnownKind, CallType<'s, R>, { KnownKind::COUNT }>,
    sees: Pairs<ValueKind, Sees<'s, R>, { ValueKind::COUNT }>,
    decides: Pairs<Compared, Same<'s, R>, { Compared::COUNT }>,
    fields: Slots<Compared, Fields<'s, R>, { Compared::COUNT }>,
    fields_known: Slots<KnownKind, Fields<'s, R>, { KnownKind::COUNT }>,
    spines: Slots<EliminationKind, Spine<'s, R>, { EliminationKind::COUNT }>,
    listens: [Slots<Told, Listens<'s, R>, LISTENERS>; Told::COUNT],
}

/// The rules of an extension. A rule about what another rule of the
/// table is about already refuses the build, with the name of the
/// second.
impl<'s, R: Run<'s>> Table<'s, R> {
    /// The table of an extension of a name, with no rule yet.
    #[must_use]
    pub(crate) const fn of(extension: &'static str) -> Self {
        Self {
            extension,
            evaluates: [None; Tag::COUNT],
            eliminates: [None; EliminationKind::COUNT],
            typing: [None; Tag::COUNT],
            computes: [None; KnownKind::COUNT],
            call_type: [None; KnownKind::COUNT],
            sees: [[None; ValueKind::COUNT]; ValueKind::COUNT],
            decides: [[None; Compared::COUNT]; Compared::COUNT],
            fields: [None; Compared::COUNT],
            fields_known: [None; KnownKind::COUNT],
            spines: [None; EliminationKind::COUNT],
            listens: [[None; LISTENERS]; Told::COUNT],
        }
    }

    /// With the rule that evaluates a term of a form.
    #[must_use]
    pub(crate) const fn evaluates(
        mut self,
        form: Tag,
        name: &'static str,
        rule: Evaluates<'s, R>,
    ) -> Self {
        let rule = one(self.extension, form, form as usize, name, rule);
        self.evaluates = joined(self.evaluates, rule);
        self
    }

    /// With the rule of what an elimination does to the value it waited
    /// for.
    #[must_use]
    pub(crate) const fn eliminates(
        mut self,
        by: EliminationKind,
        name: &'static str,
        rule: Eliminates<'s, R>,
    ) -> Self {
        let rule = one(self.extension, by, by as usize, name, rule);
        self.eliminates = joined(self.eliminates, rule);
        self
    }

    /// With how a finished term of a form is typed.
    const fn typing(mut self, form: Tag, name: &'static str, rule: Typing<'s, R>) -> Self {
        let rule = one(self.extension, form, form as usize, name, rule);
        self.typing = joined(self.typing, rule);
        self
    }

    /// With the rule that finds the type of a finished term of a form.
    #[must_use]
    pub(crate) const fn types(self, form: Tag, name: &'static str, rule: Types<'s, R>) -> Self {
        self.typing(form, name, Typing::Found(rule))
    }

    /// With the rule that checks a finished term of a form with no type
    /// of its own against the type expected of it. Where none is
    /// expected the term is refused with `otherwise`.
    #[must_use]
    pub(crate) const fn checks(
        self,
        form: Tag,
        name: &'static str,
        otherwise: Wrong,
        checks: Checks<'s, R>,
    ) -> Self {
        self.typing(form, name, Typing::Against { checks, otherwise })
    }

    /// With the two rules of a form whose terms are checked against the
    /// type expected where one is, and have their type found otherwise,
    /// where `alone` says so.
    #[must_use]
    pub(crate) const fn types_or_checks(
        self,
        form: Tag,
        name: &'static str,
        types: Types<'s, R>,
        checks: Checks<'s, R>,
        alone: Alone<'s, R>,
    ) -> Self {
        let rule = Typing::Either {
            types,
            checks,
            alone,
        };
        self.typing(form, name, rule)
    }

    /// With the rule of what a call of a declared function stated a
    /// known name computes to.
    #[must_use]
    pub(crate) const fn computes(
        mut self,
        of: KnownKind,
        name: &'static str,
        rule: Computes<'s, R>,
    ) -> Self {
        let rule = one(self.extension, of, of as usize, name, rule);
        self.computes = joined(self.computes, rule);
        self
    }

    /// With the rule of the type of a call of a declared function
    /// stated a known name.
    #[must_use]
    pub(crate) const fn call_type(
        mut self,
        of: KnownKind,
        name: &'static str,
        rule: CallType<'s, R>,
    ) -> Self {
        let rule = one(self.extension, of, of as usize, name, rule);
        self.call_type = joined(self.call_type, rule);
        self
    }

    /// With the rule of a value of a type of one head seen at a type of
    /// another.
    #[must_use]
    pub(crate) const fn sees(
        mut self,
        from: ValueKind,
        to: ValueKind,
        name: &'static str,
        rule: Sees<'s, R>,
    ) -> Self {
        let mut pairs = [[None; ValueKind::COUNT]; ValueKind::COUNT];
        pairs[from as usize][to as usize] = Some(Slot {
            extension: self.extension,
            about: (from, to),
            name,
            rule,
        });
        self.sees = joined_pairs(self.sees, pairs);
        self
    }

    /// With the rule that decides whether two values are the same,
    /// for every pair of a head of `lefts` and a head of `rights`
    /// (`Compared`). A pair has one rule: no rule is tried before
    /// another, and two rules that claim one pair refuse the build.
    #[must_use]
    pub(crate) const fn decides(
        mut self,
        lefts: &[Compared],
        rights: &[Compared],
        name: &'static str,
        rule: Same<'s, R>,
    ) -> Self {
        let mut pairs = [[None; Compared::COUNT]; Compared::COUNT];
        let mut left = 0;
        while left < lefts.len() {
            let mut right = 0;
            while right < rights.len() {
                pairs[lefts[left] as usize][rights[right] as usize] = Some(Slot {
                    extension: self.extension,
                    about: (lefts[left], rights[right]),
                    name,
                    rule,
                });
                right += 1;
            }
            left += 1;
        }
        self.decides = joined_pairs(self.decides, pairs);
        self
    }

    /// With the rule of the fields of a type of a head: the answer of
    /// its construct to whoever reads a value of the type field by
    /// field, and names no construct to ask.
    #[must_use]
    pub(crate) const fn fields(
        mut self,
        of: Compared,
        name: &'static str,
        rule: Fields<'s, R>,
    ) -> Self {
        let rule = one(self.extension, of, of as usize, name, rule);
        self.fields = joined(self.fields, rule);
        self
    }

    /// With the rule that compares two eliminations of a kind, of two
    /// values that wait.
    #[must_use]
    pub(crate) const fn spine(
        mut self,
        by: EliminationKind,
        name: &'static str,
        by_value: bool,
        rule: SameSpine<'s, R>,
    ) -> Self {
        let rule = Spine { by_value, rule };
        let rule = one(self.extension, by, by as usize, name, rule);
        self.spines = joined(self.spines, rule);
        self
    }

    /// With what an analysis does at a moment of a call. The analyses
    /// that listen to one moment are told in the order the table was
    /// joined in, so one may read the fact another said before it.
    #[must_use]
    pub(crate) const fn listens(
        mut self,
        to: Told,
        name: &'static str,
        rule: Listens<'s, R>,
    ) -> Self {
        let mut at = 0;
        while at < LISTENERS {
            if self.listens[to as usize][at].is_none() {
                self.listens[to as usize][at] = Some(Slot {
                    extension: self.extension,
                    about: to,
                    name,
                    rule,
                });
                return self;
            }
            at += 1;
        }
        panic!("{}", name)
    }

    /// With the pairs of heads whose two values are never the same: of
    /// each head of `lefts` and each of `rights`. A pair with no rule
    /// that decides it and none that says it apart refuses the build
    /// (`whole`), so a head a construct adds is decided against every
    /// other, by a rule or here, and none is left to a default.
    #[must_use]
    pub(crate) const fn apart(self, lefts: &[Compared], rights: &[Compared]) -> Self {
        self.decides(
            lefts,
            rights,
            "two heads that are never the same",
            |door, left, right, mode, fit| door.engine().heads_apart(left, right, mode, fit),
        )
    }

    /// With the rule of the fields of a type whose former the library
    /// states a known name of a kind: found by the name, before the
    /// rule of any declared type, so no rule asks what name a former
    /// plays.
    #[must_use]
    pub(crate) const fn fields_of_known(
        mut self,
        of: KnownKind,
        name: &'static str,
        rule: Fields<'s, R>,
    ) -> Self {
        let rule = one(self.extension, of, of as usize, name, rule);
        self.fields_known = joined(self.fields_known, rule);
        self
    }

    /// With the rules of another extension.
    #[must_use]
    pub(crate) const fn with(mut self, other: Self) -> Self {
        self.evaluates = joined(self.evaluates, other.evaluates);
        self.eliminates = joined(self.eliminates, other.eliminates);
        self.typing = joined(self.typing, other.typing);
        self.computes = joined(self.computes, other.computes);
        self.call_type = joined(self.call_type, other.call_type);
        self.sees = joined_pairs(self.sees, other.sees);
        self.decides = joined_pairs(self.decides, other.decides);
        self.fields = joined(self.fields, other.fields);
        self.fields_known = joined(self.fields_known, other.fields_known);
        self.spines = joined(self.spines, other.spines);
        let mut moment = 0;
        while moment < Told::COUNT {
            let mut at = 0;
            while at < LISTENERS {
                if let Some(slot) = other.listens[moment][at] {
                    let mut free = 0;
                    while free < LISTENERS && self.listens[moment][free].is_some() {
                        free += 1;
                    }
                    if free == LISTENERS {
                        panic!("{}", slot.name);
                    }
                    self.listens[moment][free] = Some(slot);
                }
                at += 1;
            }
            moment += 1;
        }
        self
    }

    /// The table, where every form of a term has a rule that evaluates
    /// it and one that types it, and every elimination has its rule; the
    /// build is refused otherwise. `Tag::Branch` is the form of no term.
    #[must_use]
    pub(crate) const fn whole(self) -> Self {
        let mut at = 0;
        while at < EliminationKind::COUNT {
            assert!(self.eliminates[at].is_some(), "an elimination has no rule");
            at += 1;
        }
        let mut at = 0;
        while at < Tag::COUNT {
            if at != Tag::Branch as usize {
                assert!(
                    self.evaluates[at].is_some(),
                    "a form of a term has no rule that evaluates it"
                );
                assert!(
                    self.typing[at].is_some(),
                    "a form of a term has no rule that types it"
                );
            }
            at += 1;
        }
        let mut left = 0;
        while left < Compared::COUNT {
            let mut right = 0;
            while right < Compared::COUNT {
                assert!(
                    self.decides[left][right].is_some(),
                    "two heads have no rule that decides them and are not said apart"
                );
                right += 1;
            }
            left += 1;
        }
        let mut at = 0;
        while at < EliminationKind::COUNT {
            assert!(
                self.spines[at].is_some(),
                "two eliminations of a kind have no rule that compares them"
            );
            at += 1;
        }
        self
    }
}

/// How the engine asks the table. Each is one read of an array.
impl<'s, R: Run<'s>> Table<'s, R> {
    #[inline]
    pub(crate) fn evaluating(&self, form: Tag) -> Option<Evaluates<'s, R>> {
        self.evaluates[form as usize].map(|slot| slot.rule)
    }

    #[inline]
    pub(crate) fn eliminating(&self, by: EliminationKind) -> Option<Eliminates<'s, R>> {
        self.eliminates[by as usize].map(|slot| slot.rule)
    }

    #[inline]
    pub(crate) fn typing_of(&self, form: Tag) -> Option<Typing<'s, R>> {
        self.typing[form as usize].map(|slot| slot.rule)
    }

    #[inline]
    pub(crate) fn computing(&self, of: KnownKind) -> Option<Computes<'s, R>> {
        self.computes[of as usize].map(|slot| slot.rule)
    }

    #[inline]
    pub(crate) fn call_typing(&self, of: KnownKind) -> Option<CallType<'s, R>> {
        self.call_type[of as usize].map(|slot| slot.rule)
    }

    #[inline]
    pub(crate) fn spine_of(&self, by: EliminationKind) -> Option<Spine<'s, R>> {
        self.spines[by as usize].map(|slot| slot.rule)
    }

    #[inline]
    pub(crate) fn fields_of_name(&self, of: KnownKind) -> Option<Fields<'s, R>> {
        self.fields_known[of as usize].map(|slot| slot.rule)
    }

    #[inline]
    pub(crate) fn fields_of(&self, of: Compared) -> Option<Fields<'s, R>> {
        self.fields[of as usize].map(|slot| slot.rule)
    }

    #[inline]
    pub(crate) fn deciding(&self, left: Compared, right: Compared) -> Option<Same<'s, R>> {
        self.decides[left as usize][right as usize].map(|slot| slot.rule)
    }

    #[inline]
    pub(crate) fn seeing(&self, from: ValueKind, to: ValueKind) -> Option<Sees<'s, R>> {
        self.sees[from as usize][to as usize].map(|slot| slot.rule)
    }

    /// What each analysis does at a moment of a call, in the order they
    /// are told in.
    #[inline]
    pub(crate) fn listening(&self, to: Told) -> impl Iterator<Item = Listens<'s, R>> + '_ {
        self.listens[to as usize]
            .iter()
            .flatten()
            .map(|slot| slot.rule)
    }

    /// Every rule of the table, in the order of the kinds and, in a
    /// kind, of what the rules are about.
    pub(crate) fn listed(&self) -> Vec<Listed> {
        fn kind<K: std::fmt::Debug, F>(
            listed: &mut Vec<Listed>,
            about: &'static str,
            slots: &[Option<Slot<K, F>>],
            question: impl Fn(&F) -> &'static str,
        ) {
            listed.extend(slots.iter().flatten().map(|slot| Listed {
                extension: slot.extension,
                question: question(&slot.rule),
                about: format!("{about}{:?}", slot.about),
                name: slot.name,
            }));
        }
        let mut listed = Vec::new();
        kind(&mut listed, "", &self.evaluates, |_| "evaluates");
        kind(&mut listed, "", &self.eliminates, |_| "eliminates");
        kind(&mut listed, "", &self.typing, |typing| match typing {
            Typing::Found(_) => "types",
            Typing::Against { .. } => "checks",
            Typing::Either { .. } => "types or checks",
        });
        kind(&mut listed, "call of ", &self.computes, |_| "computes");
        kind(&mut listed, "call of ", &self.call_type, |_| "types a call");
        kind(&mut listed, "type of head ", &self.fields, |_| "fields");
        kind(&mut listed, "type named ", &self.fields_known, |_| "fields");
        kind(&mut listed, "two ", &self.spines, |_| "compares waiting");
        for moment in &self.listens {
            kind(&mut listed, "", moment, |_| "listens");
        }
        // A rule that decides is listed once, with the pairs it is of.
        let mut decided: Vec<(&'static str, &'static str, Vec<String>)> = Vec::new();
        for slot in self.decides.iter().flatten().flatten() {
            let pair = format!("{:?}×{:?}", slot.about.0, slot.about.1);
            match decided.iter_mut().find(|(_, name, _)| *name == slot.name) {
                Some((_, _, pairs)) => pairs.push(pair),
                None => decided.push((slot.extension, slot.name, vec![pair])),
            }
        }
        listed.extend(decided.into_iter().map(|(extension, name, pairs)| Listed {
            extension,
            question: "decides",
            about: format!("{} pairs: {}", pairs.len(), pairs.join(" ")),
            name,
        }));
        for row in &self.sees {
            listed.extend(row.iter().flatten().map(|slot| Listed {
                extension: slot.extension,
                question: "sees",
                about: format!("{:?} as {:?}", slot.about.0, slot.about.1),
                name: slot.name,
            }));
        }
        listed
    }
}

/// A rule as `luminus rules` shows it.
pub struct Listed {
    /// The extension the rule is of.
    pub extension: &'static str,
    /// The kind of the rule.
    pub question: &'static str,
    /// What the rule is about.
    pub about: String,
    pub name: &'static str,
}

/// A construct of the calculus, or a subject beside it: the table of
/// its rules.
pub(crate) trait Extension<'s, R: Run<'s>> {
    const RULES: Table<'s, R>;
}

/// The rules of the kernel: of every extension, as one table. Every
/// run of the rules reads this one, so a block is written and admitted
/// under the same rules.
pub(crate) fn law<'a, 's: 'a, R: Run<'s> + 'a>() -> &'a Table<'s, R> {
    &<crate::rules::law::Law as Extension<'s, R>>::RULES
}

/// What the extensions keep while a check runs: one state for each
/// extension that asked for one. The core holds them and reads none: a
/// state is found by its type, and an extension keeps that type to
/// itself, so only the extension reaches what it keeps.
///
/// A checkpoint costs O(1): it copies nothing. A state is copied the
/// first time it is reached to be written under a checkpoint, and put
/// back where that checkpoint is rolled back, so the cost follows the
/// states an attempt writes, never those the check holds. O(the
/// extensions that keep a state) to find one.
pub struct States {
    kept: Vec<Box<dyn Kept>>,
    /// How many checkpoints are open.
    depth: u32,
    /// The depth each state was last copied at.
    copied_at: Vec<u32>,
    /// What each state written under a checkpoint held before, with the
    /// depth of the checkpoint, the innermost last.
    before: Vec<(u32, usize, Box<dyn Kept>)>,
}

/// Where the states stood when a checkpoint was taken.
pub struct StatesMark {
    depth: u32,
    before: usize,
}

/// A state the core can copy without knowing what it is.
trait Kept: std::any::Any {
    fn copied(&self) -> Box<dyn Kept>;
    fn opened(&mut self) -> &mut dyn std::any::Any;
    fn read(&self) -> &dyn std::any::Any;
}

impl<S: Clone + 'static> Kept for S {
    fn copied(&self) -> Box<dyn Kept> {
        Box::new(self.clone())
    }

    fn opened(&mut self) -> &mut dyn std::any::Any {
        self
    }

    fn read(&self) -> &dyn std::any::Any {
        self
    }
}

impl States {
    pub(crate) fn new() -> Self {
        Self {
            kept: Vec::new(),
            depth: 0,
            copied_at: Vec::new(),
            before: Vec::new(),
        }
    }

    fn found<S: 'static>(&self) -> Option<usize> {
        self.kept.iter().position(|kept| (**kept).read().is::<S>())
    }

    /// The state of the type asked, to read: none where the check has
    /// none yet.
    pub(crate) fn read<S: 'static>(&self) -> Option<&S> {
        let at = self.found::<S>()?;
        (*self.kept[at]).read().downcast_ref()
    }

    /// The state of the type asked, to write, made empty where the
    /// check has none yet. What it held is kept for the checkpoint in
    /// work, the first time it is reached under it.
    pub(crate) fn of<S: Default + Clone + 'static>(&mut self) -> &mut S {
        let at = self.found::<S>().unwrap_or_else(|| {
            self.kept.push(Box::new(S::default()));
            self.copied_at.push(0);
            self.kept.len() - 1
        });
        if self.copied_at[at] < self.depth {
            self.before
                .push((self.depth, at, (*self.kept[at]).copied()));
            self.copied_at[at] = self.depth;
        }
        self.kept[at]
            .opened()
            .downcast_mut()
            .expect("the state found is of the type asked")
    }

    /// Opens a checkpoint. O(1).
    pub(crate) fn mark(&mut self) -> StatesMark {
        let mark = StatesMark {
            depth: self.depth,
            before: self.before.len(),
        };
        self.depth += 1;
        mark
    }

    /// Puts back what each state written since the mark held. O(the
    /// states written since).
    pub(crate) fn back(&mut self, mark: StatesMark) {
        while self.before.len() > mark.before {
            let (_, at, held) = self.before.pop().expect("more than the mark");
            self.kept[at] = held;
            self.copied_at[at] = mark.depth;
        }
        for copied in &mut self.copied_at {
            *copied = (*copied).min(mark.depth);
        }
        self.depth = mark.depth;
    }

    /// Keeps what was written since the mark: what a state held before
    /// is that of the checkpoint around, where that one has none of its
    /// own. O(the states written since).
    pub(crate) fn keep(&mut self, mark: StatesMark) {
        let written = self.before.split_off(mark.before);
        for (_, at, held) in written {
            let outer = mark.depth;
            let has = self
                .before
                .iter()
                .any(|(depth, other, _)| *depth == outer && *other == at);
            if outer > 0 && !has {
                self.before.push((outer, at, held));
            }
        }
        for copied in &mut self.copied_at {
            *copied = (*copied).min(mark.depth);
        }
        self.depth = mark.depth;
    }
}

/// The keys of one question that are being answered, the outermost
/// first. A key asked while it is in work is asked inside its own
/// answer: whoever answers the question says what that means, a type
/// that holds itself for a layout. The keys are part of a state an
/// extension keeps (`States`), which names them by `Works`, so only its
/// owner asks whether a key is in work, and `Check::working` alone puts
/// one in work and takes it out: no rule threads the keys through its
/// calls, and none is left in work where its answer ends.
#[derive(Clone)]
pub(crate) struct InWork<K> {
    keys: Vec<K>,
}

impl<K> Default for InWork<K> {
    fn default() -> Self {
        Self { keys: Vec::new() }
    }
}

/// A state that holds the keys of a question in work.
pub(crate) trait Works: Default + Clone + 'static {
    type Key: Clone;
    fn in_work(&self) -> &InWork<Self::Key>;
    fn in_work_mut(&mut self) -> &mut InWork<Self::Key>;
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// Runs `inside` with a key of the question of `S` in work. O(1)
    /// beside `inside`.
    pub(crate) fn working<S: Works, T>(
        &mut self,
        key: S::Key,
        inside: impl FnOnce(&mut Self) -> T,
    ) -> T {
        self.kept.of::<S>().in_work_mut().keys.push(key);
        let answer = inside(self);
        self.kept.of::<S>().in_work_mut().keys.pop();
        answer
    }

    /// Runs `inside` with no key of the question of `S` in work, and
    /// puts back those that were: a question asked apart from the one
    /// around it. O(1) beside `inside`.
    pub(crate) fn working_anew<S: Works, T>(&mut self, inside: impl FnOnce(&mut Self) -> T) -> T {
        let outer = std::mem::take(&mut self.kept.of::<S>().in_work_mut().keys);
        let answer = inside(self);
        self.kept.of::<S>().in_work_mut().keys = outer;
        answer
    }

    /// The keys of the question of `S` in work, the outermost first.
    pub(crate) fn keys_in_work<S: Works>(&self) -> Vec<S::Key> {
        self.kept
            .read::<S>()
            .map_or_else(Vec::new, |state| state.in_work().keys.clone())
    }
}

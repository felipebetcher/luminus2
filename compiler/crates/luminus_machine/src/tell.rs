//! The tell (`Engine.v`, "the tell", "facts told"): an equation told in a
//! group, a decision, a fact, and the read of a hole's head that tells the
//! hole its imitation.
//!
//! `equate` adds the equation to the group's layer and meets the two
//! classes, in the group and in each group inside whose view holds more of
//! either. Two classes meet through their canonical members alone
//! (`meet`): two values of one head over as many parts are taken apart in
//! the same tell, part by part (`meet_one`), and any other pair is the
//! language's equation, posted as a task; a class left with a value that
//! waits and no head meets its least hole so. So a class meets each value
//! told it once, never one for each pair.
//!
//! The model's three functions are mutually recursive on a fuel no
//! meeting reaches. Here they are one loop over a stack of what is left to
//! do, taken in the model's order: a meeting is done whole, with all it
//! leads to, before the next. It ends on the store's own measure: each
//! `Equate` taken either finds its two values one in its group's layer or
//! makes two classes of a view one, and each `MeetOne` either finds its
//! pair met in its group or meets it there for the first time; a view
//! holds finitely many classes of the values the store names and the
//! parts below them.
//!
//! Time: a tell costs one find for each side, one union and its
//! meetings, in its group and in each group inside holding more of either
//! class; a meeting, one comparison of two canonical members and, taken
//! apart, an `Equate` per part.

use std::cmp::Ordering;

use crate::classes::Summary;
use crate::language::{Language, Shape};
use crate::store::{Decision, Equality, EquationTask, Facts, GroupIndex, Held, Kind, Store};

/// Who tells: the hole two makers beside each other met at, where the
/// tell is that meeting (`Engine.v`, `teller`). Where it comes from is
/// kept only while explaining, which is not written yet.
pub(crate) struct Teller<L: Language> {
    pub(crate) about: Option<L::Hole>,
}

impl<L: Language> Clone for Teller<L> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<L: Language> Copy for Teller<L> {}

impl<L: Language> Teller<L> {
    pub(crate) fn plain() -> Self {
        Teller { about: None }
    }
}

/// What is left of a tell, done from the top of the stack.
enum Step<L: Language> {
    Equate {
        group: GroupIndex,
        teller: Teller<L>,
        kept_from: Option<GroupIndex>,
        equality: Equality<L::Value>,
    },
    Meet {
        group: GroupIndex,
        teller: Teller<L>,
        one: Summary<L>,
        other: Summary<L>,
    },
    MeetOne {
        group: GroupIndex,
        teller: Teller<L>,
        one: L::Value,
        other: L::Value,
    },
    Equation {
        group: GroupIndex,
        teller: Teller<L>,
        one: L::Value,
        other: L::Value,
    },
}

/// The two in the order by structure.
fn oriented<L: Language>(language: &L, one: L::Value, other: L::Value) -> (L::Value, L::Value) {
    if language.compare_values(other, one) == Ordering::Less {
        (other, one)
    } else {
        (one, other)
    }
}

impl<L: Language> Store<L> {
    /// `one = other` told in `group` (`Engine.v`, `tell`).
    pub(crate) fn tell(
        &mut self,
        language: &L,
        group: GroupIndex,
        teller: Teller<L>,
        one: L::Value,
        other: L::Value,
    ) {
        let equality = Equality {
            one,
            other,
            by_rule: false,
        };
        self.equated(language, group, teller, None, equality);
    }

    /// `equality` told in `group`, kept from `kept_from` where a group's
    /// layer is kept into it, a decision where it is by rule (`equated`).
    pub(crate) fn equated(
        &mut self,
        language: &L,
        group: GroupIndex,
        teller: Teller<L>,
        kept_from: Option<GroupIndex>,
        equality: Equality<L::Value>,
    ) {
        let mut todo = vec![Step::Equate {
            group,
            teller,
            kept_from,
            equality,
        }];
        while let Some(step) = todo.pop() {
            match step {
                Step::Equate {
                    group,
                    teller,
                    kept_from,
                    equality,
                } => self.equate(language, &mut todo, group, teller, kept_from, equality),
                Step::Meet {
                    group,
                    teller,
                    one,
                    other,
                } => {
                    self.work.meetings += 1;
                    let both = Summary::merge(language, &one, &other);
                    if both.heads[0].is_none()
                        && let (Some(waits), Some(hole)) = (both.least_waits, both.least_hole)
                    {
                        todo.push(Step::Equation {
                            group,
                            teller,
                            one: hole,
                            other: waits,
                        });
                    }
                    if let (Some(one), Some(other)) = (one.canonical(), other.canonical()) {
                        todo.push(Step::MeetOne {
                            group,
                            teller,
                            one,
                            other,
                        });
                    }
                }
                Step::MeetOne {
                    group,
                    teller,
                    one,
                    other,
                } => self.meet_one(language, &mut todo, group, teller, one, other),
                Step::Equation {
                    group,
                    teller,
                    one,
                    other,
                } => self.equation_task(language, group, teller, one, other),
            }
        }
    }

    /// `equate`, one level: the equation added, the classes joined, and
    /// the meetings it leads to left on `todo`.
    fn equate(
        &mut self,
        language: &L,
        todo: &mut Vec<Step<L>>,
        group: GroupIndex,
        teller: Teller<L>,
        kept_from: Option<GroupIndex>,
        equality: Equality<L::Value>,
    ) {
        let Equality {
            one,
            other,
            by_rule,
        } = equality;
        self.work.equates += 1;
        let teller = self.meeting(language, group, teller, one, other);
        let one_root = self.find(group, one);
        let other_root = self.find(group, other);
        let one_already = one_root == other_root;
        if one_already && !by_rule {
            // the view joins them: the group's own layer meets them where
            // it does not join them yet, as that layer joins them
            let own = &self.layer(group).own;
            let mut parts = Vec::new();
            let mut own_summary = |value: L::Value| match own.root(value) {
                Some(root) => (Some(root), *own.kept(root)),
                None => (None, Summary::of(language, value, &mut parts)),
            };
            let ((one_own, one_class), (other_own, other_class)) =
                (own_summary(one), own_summary(other));
            if one == other || (one_own.is_some() && one_own == other_own) {
                return;
            }
            self.add_equation(language, group, equality);
            todo.push(Step::Meet {
                group,
                teller,
                one: one_class,
                other: other_class,
            });
            return;
        }
        let mut meetings_inside = Vec::new();
        let (one_class, other_class) = (
            self.summary(language, group, one),
            self.summary(language, group, other),
        );
        if !one_already {
            let mut inside = Vec::new();
            self.holding_inside(group, one_root, &mut inside);
            self.holding_inside(group, other_root, &mut inside);
            inside.sort_by_key(|g| self.depth(*g));
            for at in inside {
                if self.same_class(at, one, other) {
                    continue;
                }
                let (one_here, other_here) = (
                    self.summary(language, at, one),
                    self.summary(language, at, other),
                );
                if one_here.values <= one_class.values && other_here.values <= other_class.values {
                    continue;
                }
                let two = kept_from.and_then(|from| {
                    self.holes_of(language, [one, other]).find(|hole| {
                        language.opened(*hole)
                            && self.made_inside(from, *hole)
                            && self.made_inside(at, *hole)
                            && !self.within(at, from)
                    })
                });
                meetings_inside.push(Step::Meet {
                    group: at,
                    teller: Teller {
                        about: two.or(teller.about),
                    },
                    one: one_here,
                    other: other_here,
                });
            }
        }
        self.add_equation(language, group, equality);
        if !one_already {
            self.union(language, group, one_root, other_root);
        }
        todo.extend(meetings_inside.into_iter().rev());
        if !one_already {
            todo.push(Step::Meet {
                group,
                teller,
                one: one_class,
                other: other_class,
            });
        }
    }

    /// Two values met in `group` (`meet_one`): one head over as many parts,
    /// taken apart here; else the language's equation.
    fn meet_one(
        &mut self,
        language: &L,
        todo: &mut Vec<Step<L>>,
        group: GroupIndex,
        teller: Teller<L>,
        one: L::Value,
        other: L::Value,
    ) {
        let (one, other) = oriented(language, one, other);
        if one == other || self.layer(group).equated.contains(&(one, other)) {
            return;
        }
        let (mut one_parts, mut other_parts) = (Vec::new(), Vec::new());
        match (
            language.shape(one, &mut one_parts),
            language.shape(other, &mut other_parts),
        ) {
            (Shape::Head(one_head), Shape::Head(other_head))
                if one_head == other_head && one_parts.len() == other_parts.len() =>
            {
                self.work.taken_apart += 1;
                self.layer_mut(group).equated.insert((one, other));
                for (one, other) in one_parts.into_iter().zip(other_parts).rev() {
                    todo.push(Step::Equate {
                        group,
                        teller,
                        kept_from: None,
                        equality: Equality {
                            one,
                            other,
                            by_rule: false,
                        },
                    });
                }
            }
            _ => self.equation_task(language, group, teller, one, other),
        }
    }

    /// The language's equation of the two posted in `group`, where its own
    /// layer has not met them (`equation_task`).
    fn equation_task(
        &mut self,
        language: &L,
        group: GroupIndex,
        teller: Teller<L>,
        one: L::Value,
        other: L::Value,
    ) {
        let (one, other) = oriented(language, one, other);
        if one == other || !self.layer_mut(group).equated.insert((one, other)) {
            return;
        }
        self.work.equation_tasks += 1;
        self.tasks.push(EquationTask {
            group,
            one,
            other,
            about: teller.about,
        });
    }

    /// The holes among `values`.
    fn holes_of<const N: usize>(
        &self,
        language: &L,
        values: [L::Value; N],
    ) -> impl Iterator<Item = L::Hole> {
        let mut parts = Vec::new();
        values
            .into_iter()
            .filter_map(move |value| match language.shape(value, &mut parts) {
                Shape::Hole(hole) => Some(hole),
                _ => None,
            })
    }

    /// The teller of a tell of `one = other` in `group`: the hole two
    /// makers beside each other met at, where it meets one (`meeting`).
    fn meeting(
        &self,
        language: &L,
        group: GroupIndex,
        teller: Teller<L>,
        one: L::Value,
        other: L::Value,
    ) -> Teller<L> {
        if teller.about.is_some() {
            return teller;
        }
        Teller {
            about: self
                .holes_of(language, [one, other])
                .find(|hole| self.two_makers(language, group, *hole)),
        }
    }

    /// A hole a maker described, made by a group of `group`'s chain, where
    /// an equation `group` sees of it was kept from another group that
    /// made it too (`two_makers`).
    fn two_makers(&self, language: &L, group: GroupIndex, hole: L::Hole) -> bool {
        if !language.opened(hole) {
            return false;
        }
        let chain = &self.group(group).chain;
        let Some(kept) = chain
            .iter()
            .rev()
            .find(|g| self.layer(**g).kept_makers.contains(&hole))
        else {
            return false;
        };
        chain
            .iter()
            .any(|g| self.strictly(*g, *kept) && self.layer(*g).made.contains(&hole))
    }

    // ------------------------------------------------------------ decisions

    /// `hole`, a decided hole, decided `value` in `group` (`decided_in`):
    /// it reaches `group`'s view and every view inside. Two decisions of
    /// it meet in the innermost group whose view holds both.
    pub(crate) fn decide(
        &mut self,
        language: &L,
        group: GroupIndex,
        teller: Teller<L>,
        kept_from: Option<GroupIndex>,
        hole: L::Hole,
        value: L::Value,
    ) {
        match self.decision_of(group, hole) {
            Some(decided) => {
                if decided != value {
                    self.fail(group);
                }
            }
            None => {
                let others: Vec<GroupIndex> = self
                    .deciders(hole)
                    .iter()
                    .copied()
                    .filter(|at| {
                        self.strictly(*at, group)
                            && match self.own_decision(*at, hole) {
                                Some(Decision::One(decided)) => decided != value,
                                Some(Decision::Disagree) => true,
                                None => false,
                            }
                    })
                    .collect();
                for at in others {
                    self.fail(at);
                }
                let decision = Equality {
                    one: language.hole_value(hole),
                    other: value,
                    by_rule: true,
                };
                self.equated(language, group, teller, kept_from, decision);
            }
        }
    }

    /// An equation of `from`'s layer kept into `into`: a decision as its
    /// rule's, any other told in `into` as kept from `from`
    /// (`kept_equation`).
    pub(crate) fn keep_equation(
        &mut self,
        language: &L,
        into: GroupIndex,
        from: GroupIndex,
        equality: Equality<L::Value>,
    ) {
        let teller = Teller::plain();
        if !equality.by_rule {
            self.equated(language, into, teller, Some(from), equality);
            return;
        }
        match crate::store::decided_side(language, equality) {
            Some((hole, value)) if language.decides(hole) => {
                self.decide(language, into, teller, Some(from), hole, value);
            }
            Some((hole, _)) => {
                if self.decision_of(into, hole).is_none() {
                    self.equated(language, into, teller, Some(from), equality);
                }
            }
            None => {}
        }
    }

    // ------------------------------------------------------------ facts

    /// `value` told of `fact` in `group` (`told_in`): false where
    /// `group`'s view refuses it. Else the layer holds the join, and each
    /// group inside whose view now clashes meets the conflict, the
    /// innermost whose view holds both: the groups holding the fact inside
    /// `group`, from the outside in, a group inside one that clashed being
    /// failed already.
    pub(crate) fn told_in(
        &mut self,
        language: &L,
        root: &Facts<L>,
        group: GroupIndex,
        fact: L::Fact,
        value: L::Value,
    ) -> bool {
        match self.view_join(language, root, group, fact) {
            Held::Clashed => return false,
            Held::At(held) if language.fact_join(fact, held, value).is_none() => return false,
            Held::At(_) | Held::Unheld => {}
        }
        match self.layer(group).facts.get(&fact).copied() {
            None => self.hold_fact(group, fact, value),
            Some(own) => {
                if let Some(joined) = language.fact_join(fact, own, value) {
                    self.hold_fact(group, fact, joined);
                }
            }
        }
        let mut inside: Vec<GroupIndex> = self
            .holders(fact)
            .iter()
            .copied()
            .filter(|at| self.strictly(*at, group))
            .collect();
        inside.sort_by_key(|at| self.depth(*at));
        for at in inside {
            if !self.failed_at(at) && self.view_join(language, root, at, fact) == Held::Clashed {
                self.fail(at);
            }
        }
        true
    }

    // ------------------------------------------------------------ heads

    /// A rule in `group` read `hole`'s head, `head` over as many parts as
    /// `parts`, the part holes of its imitation (`read_head`): the read
    /// kept, and the imitation told the hole where its class does not
    /// hold it yet, its parts made in `group` and in every group that made
    /// `hole`, but not outside the innermost trial around `group`.
    pub(crate) fn read_head(
        &mut self,
        language: &L,
        group: GroupIndex,
        hole: L::Hole,
        head: L::Head,
        parts: &[L::Hole],
    ) {
        self.layer_mut(group).heads_read.insert(hole);
        let part_values: Vec<L::Value> = parts
            .iter()
            .map(|part| language.hole_value(*part))
            .collect();
        let imitation = language.with_parts(head, &part_values);
        let value = language.hole_value(hole);
        if self.same_class(group, value, imitation) {
            return;
        }
        let scope = self
            .group(group)
            .chain
            .iter()
            .rev()
            .find(|g| self.group(**g).kind == Kind::Trial)
            .copied();
        let mut makers = vec![group];
        makers.extend(
            self.makers(hole)
                .iter()
                .copied()
                .filter(|maker| scope.is_none_or(|trial| self.within(*maker, trial))),
        );
        for maker in makers {
            for part in parts {
                self.made_in(language, maker, *part);
            }
        }
        self.tell(language, group, Teller::plain(), value, imitation);
    }
}

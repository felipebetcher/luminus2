//! The words of each form that has parts, as `store.rs` lays them out:
//! the one writer of the layout, for every store that holds terms (a
//! builder, the store of terms that grows). Each encoder appends the
//! words of its form to `out`, from where `out` ends, and gives the tag
//! and the free range of the node; the store keeps the node as it keeps
//! nodes. A store gives the free range of its nodes through `Ranges`,
//! whether each mentions an unknown, and how deep each goes, which the
//! encoder joins over the parts as it reads their ranges
//! (`Encoder::mentions_unknown`, `Encoder::depth`).
//!
//! A variable, a mention, a sort and an unknown are a node alone, which
//! each store makes itself.
//!
//! Time: O(the words written), and a sort of the branches of a `match`.

use luminus_structures::{Id, Name, Table};

use crate::builder::{Bound, JoinEnds};
use crate::form::{Binder, Branch, Default, Kinded, Term};
use crate::store::{
    BIND, JOIN, LABEL, Node, OPEN, ORDERED, TAKE, Tag, UNBOUNDED, WAITS, head_word, pack_default,
    pack_kind, pack_mark, range_of,
};

/// What a store says of its nodes that an encoder reads: the free range
/// of each, and whether it mentions an unknown, where the store keeps
/// that.
pub(crate) trait Ranges {
    fn free_range(&self, node: Id<Node>) -> u32;
    fn mentions_unknown(&self, node: Id<Node>) -> bool;
    /// How deep the node goes: one more than its deepest part, and a
    /// number as many more as its magnitude (`magnitude_depth`).
    fn depth(&self, node: Id<Node>) -> u32;
}

/// A builder keeps no bit: its unknowns are read through its solutions.
impl Ranges for Table<Node> {
    fn free_range(&self, node: Id<Node>) -> u32 {
        range_of(self[node])
    }
    fn mentions_unknown(&self, _: Id<Node>) -> bool {
        false
    }
    fn depth(&self, _: Id<Node>) -> u32 {
        0
    }
}

/// The words of one form, appended to `out`, read against `ranges`, and
/// whether a part read mentions an unknown.
pub(crate) struct Encoder<'a, R: ?Sized> {
    pub(crate) ranges: &'a R,
    pub(crate) out: &'a mut Vec<u32>,
    pub(crate) mentions_unknown: bool,
    /// The depth of the deepest part read, and of a number its magnitude
    /// more.
    pub(crate) depth: u32,
}

/// A node's tag and free range, its words written.
pub(crate) type Encoded = (Tag, u32);

/// How much deeper a number goes than its type for its magnitude, the
/// words of 32 bits lowest first: the magnitude, up to `2^31`. So a
/// number's predecessor lies below it, as a reader of heads that takes a
/// number apart into the successor of another needs, for every number
/// below `2^31`.
pub(crate) fn magnitude_depth(magnitude: &[u32]) -> u32 {
    match magnitude {
        [] => 0,
        [low] => (*low).min(1 << 31),
        _ => 1 << 31,
    }
}

pub(crate) fn count(length: usize) -> u32 {
    u32::try_from(length)
        .ok()
        .filter(|length| *length < 1 << 24)
        .expect("a form holds fewer than 2^24 parts")
}

impl<R: Ranges + ?Sized> Encoder<'_, R> {
    /// The free range of a part: the one read of a part, which notes
    /// whether it mentions an unknown.
    fn part(&mut self, node: Id<Node>) -> u32 {
        self.mentions_unknown |= self.ranges.mentions_unknown(node);
        self.depth = self.depth.max(self.ranges.depth(node));
        self.ranges.free_range(node)
    }

    fn range(&mut self, term: Term) -> u32 {
        self.part(term.0)
    }

    /// The free range of a term seen from outside `binders` binders.
    fn under(&mut self, term: Term, binders: usize) -> u32 {
        self.range(term).saturating_sub(count(binders))
    }

    /// The free range of a branch seen from outside `binders` binders.
    fn branch_under(&mut self, branch: Branch, binders: usize) -> u32 {
        self.part(branch.0).saturating_sub(count(binders))
    }

    pub(crate) fn application(&mut self, function: Term, arguments: &[Term]) -> Encoded {
        let mut range = self.range(function);
        self.out.push(function.0.word());
        self.out.push(count(arguments.len()));
        for argument in arguments {
            range = range.max(self.range(*argument));
            self.out.push(argument.0.word());
        }
        (Tag::Application, range)
    }

    /// A function type, a function or a tuple type: its binders, closed
    /// by the node, then what stands inside them. A kind that waits is
    /// the word of what stands for it.
    pub(crate) fn binding(
        &mut self,
        tag: Tag,
        kind: Kinded<u32>,
        binders: impl ExactSizeIterator<Item = Binder>,
        inside: Option<Term>,
    ) -> Encoded {
        let length = binders.len();
        let mut range = inside.map_or(0, |inside| self.under(inside, length));
        let stated = match kind {
            Kinded::Is(kind) => pack_kind(kind),
            Kinded::Waits(_) => WAITS,
        };
        self.out.push(head_word(count(length), stated));
        self.out.push(inside.map_or(0, |inside| inside.0.word()));
        for (position, binder) in binders.enumerate() {
            range = range.max(self.under(binder.type_, position));
            if let Default::Given(default) = binder.default {
                range = range.max(self.under(default, position));
            }
            self.out.push(binder.type_.0.word());
            self.out.push(binder.name.map_or(0, Id::word));
            self.out
                .extend(pack_default(binder.mark, binder.constant, binder.default));
        }
        if let Kinded::Waits(word) = kind {
            self.mentions_unknown = true;
            self.out.push(word);
        }
        (tag, range)
    }

    pub(crate) fn tuple(&mut self, fields: &[Term]) -> Encoded {
        let mut range = 0;
        self.out.push(count(fields.len()));
        for field in fields {
            range = range.max(self.range(*field));
            self.out.push(field.0.word());
        }
        (Tag::Tuple, range)
    }

    /// A number of a type: a magnitude with no zero word at its high
    /// end, and whether it is below zero.
    ///
    /// # Panics
    ///
    /// Where the magnitude ends in a zero word, or zero is negative.
    pub(crate) fn number(&mut self, type_: Term, negative: bool, magnitude: &[u32]) -> Encoded {
        assert!(magnitude.last() != Some(&0), "a number has one spelling");
        assert!(!negative || !magnitude.is_empty(), "zero has no sign");
        let range = self.range(type_);
        self.depth = self.depth.saturating_add(magnitude_depth(magnitude));
        self.out
            .extend([type_.0.word(), u32::from(negative), count(magnitude.len())]);
        self.out.extend_from_slice(magnitude);
        (Tag::Number, range)
    }

    /// # Panics
    ///
    /// Where the number is zero or ends in a zero word.
    pub(crate) fn offset(&mut self, type_: Term, by: &[u32], rest: Term) -> Encoded {
        assert!(
            by.last().is_some_and(|&high| high != 0),
            "a number above zero, in its one spelling"
        );
        let range = self.range(type_).max(self.range(rest));
        self.depth = self.depth.saturating_add(magnitude_depth(by));
        self.out
            .extend([type_.0.word(), rest.0.word(), count(by.len())]);
        self.out.extend_from_slice(by);
        (Tag::Offset, range)
    }

    pub(crate) fn list(&mut self, type_: Term, items: &[Term]) -> Encoded {
        let mut range = self.range(type_);
        self.out.extend([type_.0.word(), count(items.len())]);
        for item in items {
            range = range.max(self.range(*item));
            self.out.push(item.0.word());
        }
        (Tag::List, range)
    }

    pub(crate) fn array(
        &mut self,
        type_: Term,
        cells: Term,
        items: &[Term],
        repeated: bool,
    ) -> Encoded {
        let mut range = self.range(type_).max(self.range(cells));
        self.out.extend([
            type_.0.word(),
            cells.0.word(),
            count(items.len()) << 1 | u32::from(repeated),
        ]);
        for item in items {
            range = range.max(self.range(*item));
            self.out.push(item.0.word());
        }
        (Tag::Array, range)
    }

    pub(crate) fn projection(&mut self, value: Term, field: u32) -> Encoded {
        let range = self.range(value);
        self.out.extend([value.0.word(), field]);
        (Tag::Projection, range)
    }

    pub(crate) fn field(&mut self, at: Term, type_: Term, field: u32) -> Encoded {
        let range = self.range(at).max(self.range(type_));
        self.out.extend([at.0.word(), type_.0.word(), field]);
        (Tag::Field, range)
    }

    pub(crate) fn cut(&mut self, access: Term, pieces: Term) -> Encoded {
        let range = self.range(access).max(self.range(pieces));
        self.out.extend([access.0.word(), pieces.0.word()]);
        (Tag::Cut, range)
    }

    pub(crate) fn mend(&mut self, type_: Term, shell: Term, pieces: &[Term]) -> Encoded {
        let mut range = self.range(type_).max(self.range(shell));
        self.out
            .extend([type_.0.word(), shell.0.word(), count(pieces.len())]);
        for piece in pieces {
            range = range.max(self.range(*piece));
            self.out.push(piece.0.word());
        }
        (Tag::Mend, range)
    }

    /// A form of four parts: a cast, an `ap`, a list of cells seen as an
    /// array.
    pub(crate) fn four(&mut self, tag: Tag, parts: [Term; 4]) -> Encoded {
        let mut range = 0;
        for part in parts {
            range = range.max(self.range(part));
            self.out.push(part.0.word());
        }
        (tag, range)
    }

    pub(crate) fn decided(&mut self, goal: Term, locals: u32, certificate: &[u32]) -> Encoded {
        let range = self.range(goal);
        self.out.extend([goal.0.word(), locals]);
        self.out.push(count(certificate.len()));
        self.out.extend_from_slice(certificate);
        (Tag::Decided, range)
    }

    /// A sequence, which closes the binders of its names: `names` holds
    /// the name of each binder its statements bind, in order. O(the
    /// statements and the names).
    ///
    /// # Panics
    ///
    /// When the statements do not bind exactly `names`.
    pub(crate) fn sequence(
        &mut self,
        statements: &[Bound],
        names: &[Option<Name>],
        result: Term,
    ) -> Encoded {
        let start = self.out.len();
        let mut range = self.under(result, names.len());
        self.out.extend([
            count(names.len()),
            result.0.word(),
            count(statements.len()),
            0,
        ]);
        let name_word = |name: &Option<Name>| name.map_or(0, Id::word);
        let mut before = 0;
        for statement in statements {
            match *statement {
                Bound::Take {
                    value,
                    type_,
                    constructor,
                    count: fields,
                    ref hypotheses,
                    ref others,
                    default,
                } => {
                    range = range
                        .max(self.under(value, before))
                        .max(self.under(type_, before));
                    self.out.extend([
                        head_word(fields, TAKE),
                        value.0.word(),
                        constructor,
                        default.map_or(0, |branch| branch.0.word()),
                        count(hypotheses.len()),
                        type_.0.word(),
                    ]);
                    if let Some(default) = default {
                        range = range.max(self.branch_under(default, before));
                    }
                    range = range.max(self.branches(others, before));
                    for name in &names[before..before + fields as usize] {
                        self.out.push(name_word(name));
                    }
                    let first = before + fields as usize - hypotheses.len();
                    for (position, type_) in hypotheses.iter().enumerate() {
                        range = range.max(self.under(*type_, first + position));
                        self.out.push(type_.0.word());
                    }
                    before += fields as usize;
                }
                Bound::Bind {
                    type_,
                    mark,
                    constant,
                    value,
                } => {
                    range = range
                        .max(self.under(type_, before))
                        .max(self.under(value, before));
                    self.out.extend([
                        head_word(0, BIND),
                        type_.0.word(),
                        name_word(&names[before]),
                        pack_mark(mark, constant),
                        value.0.word(),
                    ]);
                    before += 1;
                }
                Bound::Join {
                    type_,
                    value,
                    ref ends,
                } => {
                    range = range
                        .max(self.under(type_, before))
                        .max(self.under(value, before + 1));
                    let name = name_word(&names[before]);
                    let (flag, words): (u32, Vec<u32>) = match ends {
                        JoinEnds::Order(order) => (ORDERED, order.clone()),
                        JoinEnds::Unbounded => (UNBOUNDED, Vec::new()),
                        // The names of its parameters, which follow its
                        // own.
                        &JoinEnds::Rest(parameters) => (
                            LABEL,
                            names[before + 1..before + 1 + parameters as usize]
                                .iter()
                                .map(name_word)
                                .collect(),
                        ),
                    };
                    self.out.extend([
                        head_word(count(words.len()), JOIN),
                        type_.0.word(),
                        name,
                        flag,
                        value.0.word(),
                    ]);
                    self.out.extend(words);
                    before += 1;
                    if let &JoinEnds::Rest(parameters) = ends {
                        before += parameters as usize;
                    }
                }
                Bound::Open {
                    value,
                    count: fields,
                } => {
                    range = range.max(self.under(value, before));
                    self.out.extend([head_word(fields, OPEN), value.0.word()]);
                    for name in &names[before..before + fields as usize] {
                        self.out.push(name_word(name));
                    }
                    before += fields as usize;
                }
            }
        }
        assert!(before == names.len(), "the statements bind the names given");
        self.out[start + 3] = count(self.out.len() - start - 4);
        (Tag::Sequence, range)
    }

    /// A branch, which closes the binders of its names; the last names
    /// are hypotheses, of the types `hypotheses`, each under the names
    /// before it.
    ///
    /// # Panics
    ///
    /// When there are more hypotheses than names.
    pub(crate) fn branch(
        &mut self,
        names: &[Option<Name>],
        hypotheses: &[Term],
        body: Term,
    ) -> Encoded {
        let mut range = self.under(body, names.len());
        let fields = names
            .len()
            .checked_sub(hypotheses.len())
            .expect("the hypotheses are among the names");
        self.out
            .extend([count(names.len()), count(hypotheses.len()), body.0.word()]);
        for name in names {
            self.out.push(name.map_or(0, Id::word));
        }
        for (position, type_) in hypotheses.iter().enumerate() {
            range = range.max(self.under(*type_, fields + position));
            self.out.push(type_.0.word());
        }
        (Tag::Branch, range)
    }

    /// A `match`, with the proof a quotient asks where it has one.
    ///
    /// # Panics
    ///
    /// When two branches are of one constructor.
    pub(crate) fn match_(
        &mut self,
        scrutinee: Term,
        motive: Branch,
        branches: &[(u32, Branch)],
        default: Option<Branch>,
        respects: Option<Branch>,
    ) -> Encoded {
        let mut range = self.range(scrutinee).max(self.part(motive.0));
        self.out.extend([
            scrutinee.0.word(),
            motive.0.word(),
            default.map_or(0, |branch| branch.0.word()),
            respects.map_or(0, |branch| branch.0.word()),
        ]);
        for branch in [default, respects].into_iter().flatten() {
            range = range.max(self.part(branch.0));
        }
        range = range.max(self.branches(branches, 0));
        (Tag::Match, range)
    }

    /// Writes the count of some branches, then each with the number of
    /// its constructor, in the order of the numbers. The answer is their
    /// free range seen from outside `binders` binders.
    fn branches(&mut self, branches: &[(u32, Branch)], binders: usize) -> u32 {
        let mut sorted = branches.to_vec();
        sorted.sort_unstable_by_key(|(number, _)| *number);
        assert!(
            sorted.windows(2).all(|pair| pair[0].0 != pair[1].0),
            "a constructor has one branch"
        );
        self.out.push(count(sorted.len()));
        let mut range = 0;
        for (number, branch) in sorted {
            range = range.max(self.branch_under(branch, binders));
            self.out.extend([number, branch.0.word()]);
        }
        range
    }
}

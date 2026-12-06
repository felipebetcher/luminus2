//! The statements of a sequence and the cases that take a value apart:
//! a statement, a case at a cursor, its arms and its branches, and the
//! binders and names they hold.
//!
//! tidy(costless): types: the statements and cases of a term as a reader sees them, each read
//! states its cost

use crate::declaration::{Binder, Class};
use crate::form::{BranchForm, Terms};
use crate::handles::{Branch, ConstructorNumber, Offsets, Term};
use crate::inferable::Inferable;
use crate::store::StatementKind;
use luminus_structures::{Id, Name};

/// A statement of a sequence. Its terms stand under the names of the
/// statements before it.
#[derive(Clone, Copy, Debug)]
// tidy(asked_whole): a question of `SequenceStatement`
pub enum SequenceStatement<'t> {
    /// Binds one name to a value of a type.
    Bind {
        type_: Term,
        name: Option<Name>,
        mark: Option<Class>,
        /// Whether its type is written `constant T`: its value is one
        /// the checker computes, and it has no cell where code runs.
        constant: bool,
        value: Term,
    },
    /// Binds one name for each field of a value of a tuple type or of a
    /// `type` of one constructor, in the order of the fields.
    Open {
        value: Inferable,
        names: BranchNames<'t>,
    },
    /// Takes a value of a `type` apart by its constructor, the branch of
    /// one constructor being the rest of the sequence (`Take`).
    Case(Take<'t>),
    /// Binds one name to a join point: a function of the code around
    /// it, typed in its scope, whose name is never a value
    /// (`language/values.md`, `loop`). The function stands under one
    /// more name than the statement, its own, so that it may call
    /// itself; its type stands under the names before the statement.
    Join {
        type_: Term,
        name: Option<Name>,
        value: Term,
        ends: Ends<'t>,
    },
}

/// A case where a term holds it, at a cursor of a sequence
/// (`Form::case_at`): a statement, whose rest is the rest of the
/// sequence, or a `match`. Its readers read both alike.
#[derive(Clone, Copy, Debug)]
pub enum CaseAt<'t> {
    Statement(Take<'t>),
    Match(Case<'t>),
}

impl<'t> CaseAt<'t> {
    /// The value the case takes apart.
    #[must_use]
    pub fn scrutinee(self) -> Inferable {
        match self {
            Self::Statement(take) => take.scrutinee,
            Self::Match(case) => case.scrutinee,
        }
    }

    #[must_use]
    pub fn motive(self) -> Branch {
        match self {
            Self::Statement(take) => take.motive,
            Self::Match(case) => case.motive,
        }
    }

    /// The rest of a statement; none for a `match`.
    #[must_use]
    pub fn rest(self) -> Option<Rest<'t>> {
        match self {
            Self::Statement(take) => Some(take.rest),
            Self::Match(_) => None,
        }
    }

    /// Each constructor with a branch of its own, and its branch, in the
    /// order of the numbers: the rest's is none of them.
    pub fn own(self) -> impl Iterator<Item = (ConstructorNumber, Branch)> + use<'t> {
        let (branches, class) = match self {
            Self::Statement(take) => (Some(take.branches), None),
            Self::Match(case) => case.arms.split(),
        };
        branches
            .into_iter()
            .flat_map(Branches::iter)
            .chain(class.map(|class| (ConstructorNumber::ONLY, class)))
    }

    /// The branch of every constructor with none of its own and that is
    /// not the rest's.
    #[must_use]
    pub fn default(self) -> Option<Branch> {
        match self {
            Self::Statement(take) => take.default,
            Self::Match(case) => case.arms.default(),
        }
    }

    /// The proof a case on a class of a quotient holds.
    #[must_use]
    pub fn respects(self) -> Option<Branch> {
        match self {
            Self::Statement(_) => None,
            Self::Match(case) => case.arms.respects(),
        }
    }

    /// What takes the constructor of a number: its own branch, the
    /// default, the rest of the sequence, or nothing, where the rule
    /// found that no value of it reaches the case. O(log branches).
    #[must_use]
    pub fn taker(self, number: ConstructorNumber) -> Taker<'t> {
        match self {
            Self::Statement(take) if take.rest.constructor == number => Taker::Rest(take.rest),
            Self::Statement(take) => Taker::of(take.branches.get(number), take.default),
            Self::Match(case) => case.arms.taker(number),
        }
    }

    /// The motive, each branch of a constructor, the default branch, then
    /// the proof of a quotient: every branch the case holds, each under
    /// the names before it.
    pub fn branches_held(self) -> impl Iterator<Item = Branch> + use<'t> {
        std::iter::once(self.motive())
            .chain(self.own().map(|(_, branch)| branch))
            .chain(self.default())
            .chain(self.respects())
    }

    /// Each part of the case but the types of the hypotheses of its rest,
    /// each with how many names it stands under past those around it: the
    /// value it takes apart first, then the parts of each branch it holds.
    pub fn parts<'b>(
        self,
        branch_form: &impl Fn(Branch) -> BranchForm<'b>,
        part: &mut dyn FnMut(Term, u32),
    ) {
        part(self.scrutinee().term(), 0);
        for branch in self.branches_held() {
            for (term, under) in branch_form(branch).parts() {
                part(term, under);
            }
        }
    }
}

/// What takes a constructor in a case (`CaseAt::taker`).
#[derive(Clone, Copy, Debug)]
pub enum Taker<'t> {
    /// Its own branch, which binds its fields.
    Own(Branch),
    /// The default branch, which binds no field.
    Default(Branch),
    /// The rest of the sequence, whose names the statement binds.
    Rest(Rest<'t>),
    /// Nothing: the rule of the case found that no value of the
    /// constructor reaches it.
    Unreached,
}

impl Taker<'_> {
    fn of(own: Option<Branch>, default: Option<Branch>) -> Self {
        match (own, default) {
            (Some(branch), _) => Self::Own(branch),
            (None, Some(branch)) => Self::Default(branch),
            (None, None) => Self::Unreached,
        }
    }
}

/// How a join point ends: the positions of its binders that every call
/// of it inside its body goes down by, in lexicographic order, or not at
/// all (`unbounded`); or it is a label, whose body is the rest of its
/// sequence after the names of its parameters, and its value the entry.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Ends<'t> {
    Order(&'t [u32]),
    Unbounded,
    Rest(BranchNames<'t>),
}

/// A `match`, the one eliminator of a value of a `type` by its
/// constructor that is a form of its own: the value it takes apart, its
/// motive, the type of the case under one name, the value taken apart,
/// and what takes each constructor (`Arms`). Each branch binds the fields
/// of its constructor, then its hypotheses. A binding by a pattern with
/// the branches after its `else` is the same eliminator as a statement of
/// a sequence (`Take`).
#[derive(Clone, Copy, Debug)]
pub struct Case<'t> {
    pub scrutinee: Inferable,
    pub motive: Branch,
    pub arms: Arms<'t>,
}

/// What takes each constructor of the value a `match` takes apart.
/// Which constructors are left to a default branch, and which need no
/// branch since no value of them reaches the case, the type does not
/// say: a `type` declares its constructors, and the rule of the case
/// reads the declaration (`luminus_typing`, `matching.rs`).
#[derive(Clone, Copy, Debug)]
pub enum Arms<'t> {
    /// The branch of each constructor that has one of its own, by its
    /// number, and one for every other, which binds no field.
    Constructors {
        branches: Branches<'t>,
        default: Option<Branch>,
    },
    /// A case on a class of a quotient whose type is no proposition: the
    /// branch of its one constructor, and the proof that the branch gives
    /// one value for related values, under three names, two values and
    /// the proof that they are related.
    Quotient { class: Branch, respects: Branch },
}

impl<'t> Arms<'t> {
    /// The branches by constructor, or the class of a quotient.
    fn split(self) -> (Option<Branches<'t>>, Option<Branch>) {
        match self {
            Self::Constructors { branches, .. } => (Some(branches), None),
            Self::Quotient { class, .. } => (None, Some(class)),
        }
    }

    #[must_use]
    pub fn default(self) -> Option<Branch> {
        match self {
            Self::Constructors { default, .. } => default,
            Self::Quotient { .. } => None,
        }
    }

    #[must_use]
    pub fn respects(self) -> Option<Branch> {
        match self {
            Self::Constructors { .. } => None,
            Self::Quotient { respects, .. } => Some(respects),
        }
    }

    /// What takes the constructor of a number. O(log branches).
    #[must_use]
    pub fn taker(self, number: ConstructorNumber) -> Taker<'t> {
        match self {
            Self::Constructors { branches, default } => Taker::of(branches.get(number), default),
            Self::Quotient { class, .. } if number == ConstructorNumber::ONLY => Taker::Own(class),
            Self::Quotient { .. } => Taker::Unreached,
        }
    }
}

/// A statement that takes a value of a `type` apart by its constructor:
/// the value, the motive, the branch of each constructor that has one
/// and the default branch, as a `match` holds them, and the rest, the
/// branch of one more constructor that is the rest of the sequence
/// (`Rest`). Its names are names of the sequence, bound by the
/// statement, and what the case learns holds to the end of the sequence.
/// The type of the sequence where the case stands is the motive at the
/// value taken apart, and what follows it has the motive at the rest's
/// constructor over those names, as the branch of a `match` has. A case
/// on a class of a quotient that owes its proof is never one.
#[derive(Clone, Copy, Debug)]
pub struct Take<'t> {
    pub scrutinee: Inferable,
    pub motive: Branch,
    /// The branch of each constructor that has one, by its number: the
    /// rest's is none of them.
    pub branches: Branches<'t>,
    /// The branch of every constructor with no branch of its own and
    /// that is not the rest's. It binds no field.
    pub default: Option<Branch>,
    pub rest: Rest<'t>,
}

/// The constructor whose branch is the rest of a case's sequence, and
/// the names that branch binds there.
#[derive(Clone, Copy, Debug)]
pub struct Rest<'t> {
    pub constructor: ConstructorNumber,
    /// The fields of the constructor, then the hypotheses.
    pub names: BranchNames<'t>,
    /// The type of each hypothesis, the last of the names, under the
    /// names before it.
    pub hypotheses: Terms<'t>,
}

/// The record of the arms of a case that starts at `at` among `words`,
/// each word with the offset of its place: the default branch or zero,
/// the count of the pairs, then the number of a constructor and its
/// branch for each, in the order of the numbers, the rest's pair holding
/// zero for its branch. The answer is the default, the pairs and where
/// the record ends; none where the words hold none. O(1).
fn read_arms<'t>(
    words: &'t [u32],
    at: usize,
    offsets: Offsets<'t>,
) -> Option<(Option<Branch>, &'t [u32], usize)> {
    let &[default, count] = words.get(at..at + 2)? else {
        return None;
    };
    let end = at + 2 + 2 * count as usize;
    Some((offsets.branch(default, at), words.get(at + 2..end)?, end))
}

impl<'t> Case<'t> {
    /// The `match` whose record starts at `at` among `words`, each word
    /// with the offset of its place: the value taken apart, the motive,
    /// the proof of a quotient or zero, then the record of its arms
    /// (`read_arms`). With a proof, the arms are the one pair of the one
    /// constructor and no default. The one function that makes a `Case`
    /// of the record of a `match` (`store.rs`); none where the words hold
    /// none. Four others walk the same words by their offsets and make no
    /// `Case`, so a change of the layout changes them too: `arms_record`
    /// (`builder.rs`) writes them, `copy_arms` and `arms_words`
    /// (`block.rs`) and `arms_children` and `record_length` (`share.rs`)
    /// read them. O(1).
    pub(crate) fn read(words: &'t [u32], at: usize, offsets: Offsets<'t>) -> Option<Self> {
        let &[scrutinee, motive, respects] = words.get(at..at + 3)? else {
            return None;
        };
        let (default, pairs, _) = read_arms(words, at + 3, offsets)?;
        let arms = match offsets.branch(respects, at + 2) {
            None => Arms::Constructors {
                branches: Branches {
                    words: pairs,
                    offsets: offsets.from(at + 5),
                    rest: None,
                },
                default,
            },
            Some(respects) => {
                let (None, &[0, class]) = (default, pairs) else {
                    return None;
                };
                Arms::Quotient {
                    class: offsets.branch(class, at + 6)?,
                    respects,
                }
            }
        };
        Some(Case {
            scrutinee: Inferable::known(offsets.term_at(scrutinee, at)?),
            motive: offsets.branch(motive, at + 1)?,
            arms,
        })
    }
}

/// An arm of a case: its motive, the branch a constructor takes, the
/// default branch, or the proof a case on a quotient holds that its
/// branch gives one value for related values.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Arm {
    Motive,
    Constructor(ConstructorNumber),
    Default,
    Respects,
}

impl<'t> SequenceStatement<'t> {
    /// A statement that binds a name: its type, its name, its mark, whether
    /// it is a constant, and its value. O(1).
    #[expect(
        clippy::type_complexity,
        reason = "the fields of the variant, each in its place"
    )]
    #[must_use]
    pub fn bind(self) -> Option<(Term, Option<Name>, Option<Class>, bool, Term)> {
        match self {
            Self::Bind {
                type_,
                name,
                mark,
                constant,
                value,
            } => Some((type_, name, mark, constant, value)),
            Self::Open { .. } | Self::Case(..) | Self::Join { .. } => None,
        }
    }

    /// A statement that opens a value into names: the value and the names.
    /// O(1).
    #[must_use]
    pub fn open(self) -> Option<(Inferable, BranchNames<'t>)> {
        match self {
            Self::Open { value, names } => Some((value, names)),
            Self::Bind { .. } | Self::Case(..) | Self::Join { .. } => None,
        }
    }

    /// A case that takes a value apart, with its rest. O(1).
    #[must_use]
    pub fn case(self) -> Option<Take<'t>> {
        match self {
            Self::Case(take) => Some(take),
            Self::Bind { .. } | Self::Open { .. } | Self::Join { .. } => None,
        }
    }

    /// Each part of the statement, with how many names of the sequence
    /// it stands under past those before the statement: the parts of
    /// `Form::parts`. The value a case takes apart is its first.
    pub fn parts<'b>(
        self,
        branch_form: &impl Fn(Branch) -> BranchForm<'b>,
        part: &mut dyn FnMut(Term, u32),
    ) {
        match self {
            Self::Bind { type_, value, .. } => {
                part(type_, 0);
                part(value, 0);
            }
            Self::Open { value, .. } => part(value.term(), 0),
            Self::Join { type_, value, .. } => {
                part(type_, 0);
                part(value, 1);
            }
            Self::Case(take) => {
                part(take.scrutinee.term(), 0);
                for (type_, under) in self.stated() {
                    part(type_, under);
                }
                for branch in CaseAt::Statement(take).branches_held() {
                    for (term, under) in branch_form(branch).parts() {
                        part(term, under);
                    }
                }
            }
        }
    }

    /// The type of each hypothesis of the rest of a case, with how many
    /// of the names of the statement it stands under.
    pub fn stated(self) -> impl Iterator<Item = (Term, u32)> + use<'t> {
        let (names, hypotheses) = match self {
            Self::Case(take) => (take.rest.names.len(), take.rest.hypotheses),
            Self::Bind { .. } | Self::Open { .. } | Self::Join { .. } => (
                0,
                Terms {
                    words: &[],
                    offsets: Offsets::NONE,
                },
            ),
        };
        let fields = (names - hypotheses.len()) as u32;
        hypotheses
            .iter()
            .enumerate()
            .map(move |(position, type_)| (type_, fields + position as u32))
    }

    /// How many names the statement binds.
    #[must_use]
    pub fn slots(&self) -> u32 {
        match self {
            Self::Bind { .. } => 1,
            Self::Join { ends, .. } => match ends {
                Ends::Rest(parameters) => 1 + parameters.len() as u32,
                Ends::Order(_) | Ends::Unbounded => 1,
            },
            Self::Open { names, .. } => names.len() as u32,
            Self::Case(take) => take.rest.names.len() as u32,
        }
    }
}

/// Where a statement of a sequence starts among the statements.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StatementCursor(pub(crate) u32);

impl StatementCursor {
    /// Where a `match` stands, as its one case (`Form::case_at`).
    pub const MATCH: Self = Self(0);

    /// Where a reader of a `match` stands once it read its case.
    pub const PAST_MATCH: Self = Self(1);

    /// The cursor as a number, for whoever keeps where a sequence
    /// stopped.
    #[must_use]
    pub fn word(self) -> u32 {
        self.0
    }
}

/// The statements of a sequence. They are read in order, each in O(1).
#[derive(Clone, Copy, Debug)]
pub struct Statements<'t> {
    pub(crate) words: &'t [u32],
    pub(crate) count: u32,
    pub(crate) slots: u32,
    /// One offset for each word of the statements, read where the word
    /// is a term or a branch.
    pub(crate) offsets: Offsets<'t>,
}

impl<'t> Statements<'t> {
    /// How many statements there are.
    #[must_use]
    pub fn len(self) -> usize {
        self.count as usize
    }

    #[must_use]
    pub fn is_empty(self) -> bool {
        self.count == 0
    }

    /// How many names the statements bind together.
    #[must_use]
    pub fn slots(self) -> u32 {
        self.slots
    }

    /// Where the first statement starts.
    #[must_use]
    pub fn start(self) -> StatementCursor {
        StatementCursor(0)
    }

    /// The statement at a cursor and where the next one starts; none past
    /// the last, and none where the words there hold no statement, which
    /// a block read from bytes is refused for (`store.rs`,
    /// `sequence_stands`). The one decoder of the record of a statement.
    #[must_use]
    pub fn read(self, cursor: StatementCursor) -> Option<(SequenceStatement<'t>, StatementCursor)> {
        let at = cursor.0 as usize;
        let head = *self.words.get(at)?;
        let term = |at: usize| self.offsets.term_at(*self.words.get(at)?, at);
        let count = crate::store::head_count(head) as usize;
        let (statement, next) = match crate::store::statement_kind(head) {
            StatementKind::Bind => {
                let &[_, _, name, mark, _] = self.words.get(at..at + 5)? else {
                    return None;
                };
                let (mark, constant) = crate::store::unpack_mark(mark);
                let statement = SequenceStatement::Bind {
                    type_: term(at + 1)?,
                    name: Id::from_word(name),
                    mark,
                    constant,
                    value: term(at + 4)?,
                };
                (statement, at + 5)
            }
            StatementKind::Open => {
                let statement = SequenceStatement::Open {
                    value: Inferable::known(term(at + 1)?),
                    names: BranchNames {
                        words: self.words.get(at + 2..at + 2 + count)?,
                    },
                };
                (statement, at + 2 + count)
            }
            StatementKind::Join => {
                let &[_, _, name, ends, _] = self.words.get(at..at + 5)? else {
                    return None;
                };
                let words = self.words.get(at + 5..at + 5 + count)?;
                let statement = SequenceStatement::Join {
                    type_: term(at + 1)?,
                    name: Id::from_word(name),
                    value: term(at + 4)?,
                    ends: match ends {
                        crate::store::UNBOUNDED => Ends::Unbounded,
                        crate::store::LABEL => Ends::Rest(BranchNames { words }),
                        _ => Ends::Order(words),
                    },
                };
                (statement, at + 5 + count)
            }
            StatementKind::Case => {
                let &[_, hypotheses, rest, _, motive] = self.words.get(at..at + 5)? else {
                    return None;
                };
                let (default, pairs, names) = read_arms(self.words, at + 5, self.offsets)?;
                let rest = rest as usize;
                let &[constructor, 0] = pairs.get(2 * rest..2 * rest + 2)? else {
                    return None;
                };
                let types = names + count;
                let next = types + hypotheses as usize;
                let take = Take {
                    scrutinee: Inferable::known(term(at + 3)?),
                    motive: self.offsets.branch(motive, at + 4)?,
                    branches: Branches {
                        words: pairs,
                        offsets: self.offsets.from(at + 7),
                        rest: Some(rest),
                    },
                    default,
                    rest: Rest {
                        constructor: ConstructorNumber(constructor),
                        names: BranchNames {
                            words: self.words.get(names..types)?,
                        },
                        hypotheses: Terms {
                            words: self.words.get(types..next)?,
                            offsets: self.offsets.from(types),
                        },
                    },
                };
                (SequenceStatement::Case(take), next)
            }
        };
        Some((statement, StatementCursor(next as u32)))
    }

    /// The cursor that has a word, as `StatementCursor::word` gave it.
    #[must_use]
    pub fn at(self, word: u32) -> StatementCursor {
        StatementCursor(word)
    }

    pub fn iter(self) -> impl Iterator<Item = SequenceStatement<'t>> {
        let mut cursor = self.start();
        std::iter::from_fn(move || {
            let (statement, next) = self.read(cursor)?;
            cursor = next;
            Some(statement)
        })
    }
}

/// The branches of a case, each with the number of its constructor, in
/// the order of the numbers: the pairs of the record of its arms
/// (`read_arms`), but the rest's, which holds no branch.
#[derive(Clone, Copy, Debug)]
pub struct Branches<'t> {
    pub(crate) words: &'t [u32],
    /// The offset of the branch of the pair `index` is at `2 * index +
    /// 1`, beside the words of the pairs.
    pub(crate) offsets: Offsets<'t>,
    /// The pair of the rest, of a statement.
    pub(crate) rest: Option<usize>,
}

impl Branches<'_> {
    fn pairs(self) -> usize {
        self.words.len() / 2
    }

    fn at(self, index: usize) -> Option<Branch> {
        if self.rest == Some(index) {
            return None;
        }
        self.offsets
            .branch(self.words[2 * index + 1], 2 * index + 1)
    }

    /// How many constructors have a branch.
    #[must_use]
    pub fn len(self) -> usize {
        self.pairs() - usize::from(self.rest.is_some())
    }

    #[must_use]
    pub fn is_empty(self) -> bool {
        self.len() == 0
    }

    /// The branch of the constructor of a number. O(log branches).
    #[must_use]
    pub fn get(self, number: ConstructorNumber) -> Option<Branch> {
        let (mut low, mut high) = (0, self.pairs());
        while low < high {
            let middle = (low + high) / 2;
            match self.words[2 * middle].cmp(&number.0) {
                std::cmp::Ordering::Less => low = middle + 1,
                std::cmp::Ordering::Greater => high = middle,
                std::cmp::Ordering::Equal => return self.at(middle),
            }
        }
        None
    }

    /// Each branch with the number of its constructor, in order.
    pub fn iter(self) -> impl Iterator<Item = (ConstructorNumber, Branch)> {
        (0..self.pairs()).filter_map(move |index| {
            self.at(index)
                .map(|branch| (ConstructorNumber(self.words[2 * index]), branch))
        })
    }

    /// Whether the pairs are in the order of their numbers, one for each
    /// number, and each holds a branch but the rest's: what a block read
    /// from bytes is refused for where it is not (`store.rs`,
    /// `sequence_stands`). O(the pairs).
    pub(crate) fn stand(self) -> bool {
        let increasing =
            (1..self.pairs()).all(|index| self.words[2 * index - 2] < self.words[2 * index]);
        increasing
            && (0..self.pairs())
                .all(|index| (self.rest == Some(index)) == (self.words[2 * index + 1] == 0))
    }
}

/// The binders of a function or of a function type.
#[derive(Clone, Copy, Debug)]
pub struct Binders<'t> {
    pub(crate) words: &'t [u32],
    /// Two offsets for each binder: its type, then its default.
    pub(crate) offsets: Offsets<'t>,
}

impl Binders<'_> {
    #[must_use]
    pub fn len(self) -> usize {
        self.words.len() / 3
    }

    #[must_use]
    pub fn is_empty(self) -> bool {
        self.words.is_empty()
    }

    #[must_use]
    pub fn get(self, index: usize) -> Binder {
        let words = &self.words[index * 3..index * 3 + 3];
        let (mark, constant, default) =
            crate::store::unpack_mark_and_default(words[2], self.offsets.of(2 * index + 1));
        Binder {
            type_: self.offsets.term(words[0], 2 * index),
            name: Id::from_word(words[1]),
            mark,
            constant,
            default,
        }
    }
}

/// The names a branch binds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BranchNames<'t> {
    pub(crate) words: &'t [u32],
}

impl BranchNames<'_> {
    #[must_use]
    pub fn len(self) -> usize {
        self.words.len()
    }

    #[must_use]
    pub fn is_empty(self) -> bool {
        self.words.is_empty()
    }

    #[must_use]
    pub fn get(self, index: usize) -> Option<Name> {
        Id::from_word(self.words[index])
    }
}

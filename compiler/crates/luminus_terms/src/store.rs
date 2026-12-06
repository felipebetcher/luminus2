//! How the terms of one block are held, in a builder and frozen.
//!
//! A node is 8 bytes: a word with the tag in its low 8 bits and a field of
//! 24 bits above, then a word of payload. A variable, a mention, a sort and
//! an unknown are a node alone. The longer forms keep their parts in the
//! words of `extra`, 4 bytes for each child, and their payload is where
//! those words start. This is the layout of Zig's `InternPool`
//! (`src/InternPool.zig`, `Item` and `extra`).
//!
//! | Form | Field | Payload | Words of `extra` |
//! |---|---|---|---|
//! | variable | free range | index | |
//! | mention | target | in a builder its site, or zero; in a block whether it has one | |
//! | sort | class | in a builder its site, or zero at the lowest level; in a block whether it has one | |
//! | unknown | free range | the unknown | |
//! | application | free range | start | function, count, arguments |
//! | function, function type | free range | start | count and kind, body or result, then type, name, mark, whether it is `constant`, and default of each binder; in a builder, where the kind waits, then its unknown |
//! | branch | free range | start | count of names, count of hypotheses, body, names, then the type of each hypothesis |
//! | sequence | free range | start | names bound, result, count, words of the statements, then each statement |
//! | `match` | free range | start | the value it takes apart, its motive, the proof of a quotient or zero, then the record of its arms |
//! | tuple type | free range | start | as a function type, with no result |
//! | tuple | free range | start | count, fields |
//! | projection | free range | start | value, field |
//! | cast | free range | start | from, to, proof, value |
//! | ap | free range | start | family, left, right, proof |
//! | number | free range | start | type, whether it is negative, count, the words of its magnitude |
//! | list | free range | start | type, count, items |
//! | offset | free range | start | type, the value it is more than, count, the words of how much |
//! | decided | free range | start | goal, the count of its locals, count, the words of the certificate |
//! | primitive | free range | start | type, the primitive, its second number, count, parts |
//!
//! A statement of a sequence starts with a word whose low two bits say
//! what it is. One that binds a name is five words: zero, its type, its
//! name, its mark with whether it is `constant`, its value. One that opens a value is the count of its
//! names above the two bits, the value, then the names. A case is the
//! count of the names of its rest above the two bits, the count of the
//! hypotheses of its rest, which of its pairs is its rest's, the value
//! it takes apart, its motive, the record of its arms, then the names of
//! its rest and the type of each of its hypotheses. One that binds a join point is the
//! count of the positions its order lists above the two bits, its type,
//! its name, one if it is `unbounded` and zero otherwise, its function,
//! then those positions. The last names of a branch, and of the rest of
//! a case, are its hypotheses, and the type of each stands under the
//! names before it. The record of the arms of a case is its default
//! branch or zero, the count of its pairs, then the number of a
//! constructor and its branch for each, in the order of the numbers, the
//! rest's pair holding zero: so the rest's constructor is one of the
//! numbers, and a branch beside it of that constructor cannot be written
//! (`read_arms`). A `match` is the value it takes apart, its motive, the
//! proof a quotient asks or zero, then the record of its arms, which
//! with a proof is one pair, of the one constructor, and no default
//! (`Case::read`). A sequence of n statements is one node and O(n) words
//! beside the branches, and its statements are read in order, each in
//! O(1). A case with no rest is a `match`, a node of its own: so a case
//! among the statements has a rest, and a sequence ends in its result,
//! by the form each is written in. Reading a sequence back is
//! `read_sequence` and `Statements::read`, and a block read from bytes
//! whose sequence they do not read whole, whose `match` holds no case,
//! or whose case holds two pairs of one constructor, is refused
//! (`sequence_stands`, `match_stands`).
//!
//! The free range of a term is one more than its highest free variable,
//! exact, and zero when it is closed (Lean's `looseBVarRange`,
//! `src/Lean/Expr.lean`). Reading a form is O(1), and so is its free range.
//!
//! A builder writes a site in its node. A frozen block holds each
//! structure once and its sites in one vector beside the nodes, with
//! where the sites of each child start beside the words of a node that
//! has a site below it (`share.rs`): a term is a node and a start.
//!
//! The word of a primitive holds what it is in its low four bits, room
//! for sixteen, and above them its number: the constructor of a
//! `FieldAddress`, one for a cut and a mend through an instance, a
//! `RepeatedArray` and a `Viewed` move `into` the view, else zero; the
//! word after it is its second number, the field of a `FieldAddress`,
//! else zero (`pack_primitive`). Its parts are those of its variant, in
//! order (`Primitive::parts`), and `read_primitive` reads them back by
//! name.
//!
//! A number and a list are one node whatever their size: a numeral of n
//! bits is n/32 words, and a list of n items n words, read in a loop.

use std::sync::Arc;

use luminus_structures::{Id, Names, Table};

use crate::block::Block;
use crate::declaration::{Class, Declaration, Default, Kind, Kinded};
use crate::form::{BranchForm, Form, Inferables, Terms};
use crate::handles::{Branch, ConstructorNumber, Member, Offsets, Site, Target, Term, Unknown};
use crate::inferable::Inferable;
use crate::known::Primitive;
use crate::statements::{Binders, BranchNames, Case, Statements};
use crate::{Import, Read};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Node {
    pub(crate) head: u32,
    pub(crate) payload: u32,
}

/// What a node is, in the low byte of its head: the form of a term
/// without its parts (`Read::tag`). Each walk of the store matches every
/// tag, with no arm for the others, so a tag added is a case each must
/// say what to do with.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Tag {
    Variable = 0,
    Mention = 1,
    Sort = 2,
    Unknown = 3,
    Application = 4,
    FunctionType = 5,
    Function = 6,
    Branch = 7,
    Sequence = 8,
    TupleType = 9,
    Tuple = 10,
    Projection = 11,
    Cast = 12,
    Ap = 13,
    Number = 14,
    List = 15,
    Offset = 16,
    Decided = 17,
    Primitive = 18,
    Match = 19,
}

impl Tag {
    /// Every tag, by its number.
    pub(crate) const ALL: [Self; 20] = [
        Self::Variable,
        Self::Mention,
        Self::Sort,
        Self::Unknown,
        Self::Application,
        Self::FunctionType,
        Self::Function,
        Self::Branch,
        Self::Sequence,
        Self::TupleType,
        Self::Tuple,
        Self::Projection,
        Self::Cast,
        Self::Ap,
        Self::Number,
        Self::List,
        Self::Offset,
        Self::Decided,
        Self::Primitive,
        Self::Match,
    ];
}

/// The first word of a statement of a sequence and of a node that
/// binds names: a count above three bits that say what it is, the kind
/// of a statement (`BIND`, `OPEN`, `CASE`, `JOIN`) or of a function type. These are
/// the one encoder and the one decoder of that word.
// tidy(decides head_word_encoded): the one encoder of a head word
pub(crate) fn head_word(count: u32, kind: u32) -> u32 {
    debug_assert!(kind < 8, "three bits say what the node is");
    count << 3 | kind
}

// tidy(decides head_count_decoded): the one decoder of the count of a head word
pub(crate) fn head_count(word: u32) -> u32 {
    word >> 3
}

// tidy(decides head_kind_decoded): the one decoder of the kind of a head word
pub(crate) fn head_kind(word: u32) -> u32 {
    word & 0b111
}

/// The low two bits of the first word of a statement of a sequence.
// tidy(constant): the kinds of a statement, and the kind that waits in the word of a binding
pub(crate) const BIND: u32 = 0;
pub(crate) const OPEN: u32 = 1;
pub(crate) const CASE: u32 = 2;
pub(crate) const JOIN: u32 = 3;

/// The fourth word of a join point: how it ends. A label's head counts
/// its parameters, whose names follow, where another's counts its order.
// tidy(constant): how a join point ends, in its fourth word
pub(crate) const ORDERED: u32 = 0;
pub(crate) const UNBOUNDED: u32 = 1;
pub(crate) const LABEL: u32 = 2;

/// How many names the join point whose first word is at `at` binds: its
/// own, and a label's parameters after it.
pub(crate) fn join_names(words: &[u32], at: usize) -> u32 {
    1 + match words[at + 3] {
        LABEL => head_count(words[at]),
        _ => 0,
    }
}

/// What a statement of a sequence is, from its first word: each walk of
/// the statements matches every kind, with no arm for the others.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum StatementKind {
    Bind,
    Open,
    Case,
    Join,
}

pub(crate) fn statement_kind(word: u32) -> StatementKind {
    match head_kind(word) {
        BIND => StatementKind::Bind,
        OPEN => StatementKind::Open,
        CASE => StatementKind::Case,
        _ => StatementKind::Join,
    }
}

/// The greatest value of the field of a node: a block has fewer
/// members and imports than this, and no term of it stands under more
/// binders.
// tidy(constant): a bound: a block past it is refused at freeze (FreezeError::TooLarge), reported
// as a budget passed
pub(crate) const FIELD_LIMIT: u32 = (1 << 24) - 1;

/// A field past `FIELD_LIMIT`: the block is larger than a block holds.
#[derive(Clone, Copy, Debug)]
pub(crate) struct TooLarge;

impl Node {
    /// A node; none where its field is past what a node holds.
    pub(crate) fn new(tag: Tag, field: u32, payload: u32) -> Result<Self, TooLarge> {
        if field > FIELD_LIMIT {
            return Err(TooLarge);
        }
        Ok(Self {
            head: tag as u32 | field << 8,
            payload,
        })
    }

    pub(crate) fn tag(self) -> Tag {
        Tag::ALL[(self.head & 0xff) as usize]
    }

    pub(crate) fn field(self) -> u32 {
        self.head >> 8
    }
}

/// A member of a block with what freezing derives of it.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Entry {
    pub(crate) declaration: Declaration,
    pub(crate) constructors: Vec<Member>,
    pub(crate) height: u32,
    pub(crate) written: crate::declaration::Written,
    pub(crate) stated: crate::declaration::Stated,
}

pub(crate) struct Store {
    pub(crate) nodes: Table<Node>,
    pub(crate) extra: Vec<u32>,
    /// The block and the member each slot of a frozen block's imports
    /// names. A builder holds its own (`TermBuilder::imports`), and this
    /// is empty there.
    pub(crate) imports: Vec<(Arc<Block>, Member)>,
    pub(crate) names: Names,
    pub(crate) members: Vec<Option<Entry>>,
    pub(crate) sites: u32,
    /// The sites that are paths: the site, the site of this block it is
    /// read under, and the site of the block mentioned there. In the order
    /// of the sites.
    pub(crate) paths: Vec<(u32, u32, u32)>,
    /// For each site, by its index, one more than the slot of the imports
    /// that the mention at the site names, or zero.
    pub(crate) mentioned: Vec<u32>,
    /// The mention of the lemma of each rule of computation the check of
    /// a frozen block reads.
    pub(crate) rules: Vec<Term>,
    /// For each unknown of a builder, how many binders were open when it
    /// was made. A frozen block has none.
    pub(crate) unknowns: Vec<u32>,
    /// Whether the store holds each structure once with its sites beside
    /// it (`share.rs`): a frozen block does, a builder does not.
    pub(crate) shared: bool,
    /// The sites of a shared store, read at the start a term holds.
    pub(crate) site_words: Vec<u32>,
    /// The offsets of the children of each node of a shared store that
    /// has a site below it.
    pub(crate) offsets: Vec<u32>,
    /// For each node, by its index, one more than where its offsets
    /// start, or zero for a node with no site below it.
    pub(crate) offset_starts: Vec<u32>,
}

pub(crate) fn pack_target(target: Target) -> u32 {
    match target {
        Target::Own(member) => member.0 << 1,
        Target::Imported(import) => import.0 << 1 | 1,
    }
}

pub(crate) fn unpack_target(field: u32) -> Target {
    if field & 1 == 0 {
        Target::Own(Member(field >> 1))
    } else {
        Target::Imported(Import(field >> 1))
    }
}

pub(crate) fn pack_class(class: Option<Class>) -> u32 {
    match class {
        None => 0,
        Some(Class::Free) => 1,
        Some(Class::Linear) => 2,
        Some(Class::Tracked) => 3,
        Some(Class::Ghost) => 4,
        Some(Class::Proposition) => 5,
    }
}

pub(crate) fn unpack_class(word: u32) -> Option<Class> {
    match word {
        1 => Some(Class::Free),
        2 => Some(Class::Linear),
        3 => Some(Class::Tracked),
        4 => Some(Class::Ghost),
        5 => Some(Class::Proposition),
        _ => None,
    }
}

/// The bits of the word of a primitive that say what it is; its number
/// stands above them.
// tidy(constant): the bits of the word of a primitive that say which it is, a layout
const PRIMITIVE_BITS: u32 = 4;

/// The two words of a primitive: what it is with its number above, and
/// its second number.
///
/// # Errors
///
/// Where the constructor of a `FieldAddress` is past what the word holds
/// above its four bits, which a block of so many constructors is refused
/// for (`TooLarge`).
pub(crate) fn pack_primitive<I, C>(primitive: &Primitive<I, C>) -> Result<[u32; 2], TooLarge> {
    let (kind, number, second) = match *primitive {
        Primitive::FieldAddress {
            constructor, field, ..
        } => (0, constructor.0, field),
        Primitive::Cut { .. } => (1, 0, 0),
        Primitive::CutThrough { .. } => (1, 1, 0),
        Primitive::Mend { .. } => (2, 0, 0),
        Primitive::MendThrough { .. } => (2, 1, 0),
        Primitive::Array { .. } => (3, 0, 0),
        Primitive::RepeatedArray { .. } => (3, 1, 0),
        Primitive::Sized { .. } => (4, 0, 0),
        Primitive::View { .. } => (5, 0, 0),
        Primitive::Viewed { into, .. } => (6, u32::from(into), 0),
        Primitive::Tag { .. } => (7, 0, 0),
    };
    if number >= 1 << (32 - PRIMITIVE_BITS) {
        return Err(TooLarge);
    }
    Ok([number << PRIMITIVE_BITS | kind, second])
}

/// The primitive whose record starts at `start` in `extra`, past its
/// type, each part with its offset; none where the record is no
/// primitive's: its words past `extra`, a word `pack_primitive` writes
/// for none, a part that is no term, or a count of parts other than it
/// takes. The one decoder of the record `pack_primitive` and the builder
/// write: a block read from bytes is refused where it gives none
/// (`bytes.rs`), so a form read from a store gives one. O(1): a list is
/// read where its parts are.
pub(crate) fn read_primitive<'t>(
    extra: &'t [u32],
    start: usize,
    offsets: Offsets<'t>,
) -> Option<Primitive<Inferables<'t>, Terms<'t>>> {
    let &[_, word, second, count] = extra.get(start..start + 4)? else {
        return None;
    };
    let parts = extra.get(start + 4..start + 4 + count as usize)?;
    // The children of the node are its type, then its parts.
    let term = |position: usize| {
        Id::<Node>::from_word(*parts.get(position)?)?;
        Some(offsets.term(parts[position], 1 + position))
    };
    let inferred = |position: usize| term(position).map(Inferable::known);
    let list = |from: usize| Terms {
        words: &parts[from..],
        offsets: offsets.from(1 + from),
    };
    let what = word & ((1 << PRIMITIVE_BITS) - 1);
    let number = word >> PRIMITIVE_BITS;
    Some(match (what, number, second, parts.len()) {
        (0, constructor, field, 1) => Primitive::FieldAddress {
            constructor: ConstructorNumber(constructor),
            field,
            address: inferred(0)?,
        },
        (1, 0, 0, 1) => Primitive::Cut {
            access: inferred(0)?,
        },
        (1, 1, 0, 2) => Primitive::CutThrough {
            instance: inferred(0)?,
            token: inferred(1)?,
        },
        (2, 0, 0, 1..) => Primitive::Mend {
            shell: inferred(0)?,
            pieces: Inferables(list(1)),
        },
        (2, 1, 0, 1..) => Primitive::MendThrough {
            instance: inferred(0)?,
            pieces: Inferables(list(1)),
        },
        (3, 0, 0, 1..) => Primitive::Array {
            cells_type: term(0)?,
            items: list(1),
        },
        (3, 1, 0, 2) => Primitive::RepeatedArray {
            cells_type: term(0)?,
            item: term(1)?,
        },
        (4, 0, 0, 3) => Primitive::Sized {
            cells: inferred(0)?,
            proof: term(1)?,
            statement: inferred(2)?,
        },
        (5, 0, 0, 1..) => Primitive::View {
            address: inferred(0)?,
            values: Inferables(list(1)),
        },
        (6, into @ (0 | 1), 0, 1) => Primitive::Viewed {
            into: into == 1,
            token: inferred(0)?,
        },
        (7, 0, 0, 2) => Primitive::Tag {
            token: inferred(0)?,
            value: inferred(1)?,
        },
        _ => return None,
    })
}

/// The sequence whose record starts at `start` in `extra`: its
/// statements and its result. None where the record holds no result.
/// The one decoder of the head of a sequence; each statement is read by
/// `Statements::read`. O(1).
pub(crate) fn read_sequence<'t>(
    extra: &'t [u32],
    start: usize,
    offsets: Offsets<'t>,
) -> Option<(Statements<'t>, Term)> {
    let &[slots, result, count, words] = extra.get(start..start + 4)? else {
        return None;
    };
    let statements = Statements {
        words: extra.get(start + 4..start + 4 + words as usize)?,
        count,
        slots,
        offsets: offsets.from(1),
    };
    Some((statements, offsets.term_at(result, 0)?))
}

/// Whether the record of a sequence at `start` is one: it has a result,
/// and its statements read one after another to the end of their words,
/// as many as it counts and binding the names it counts, each case among
/// them with its rest among its arms and one branch for every other
/// constructor it names (`Branches::stand`). A block read from bytes is
/// refused where one is not (`bytes.rs`), as where a `match` holds no
/// case (`match_stands`), so no reader of a form meets a sequence with no
/// end, a statement that is none, or two arms of one constructor.
/// O(the statements and their branches).
pub(crate) fn sequence_stands(extra: &[u32], start: usize) -> bool {
    let Some((statements, _)) = read_sequence(extra, start, Offsets::NONE) else {
        return false;
    };
    let (mut cursor, mut count, mut slots) = (statements.start(), 0u64, 0u64);
    while let Some((statement, next)) = statements.read(cursor) {
        if statement.case().is_some_and(|take| !take.branches.stand()) {
            return false;
        }
        count += 1;
        slots += u64::from(statement.slots());
        cursor = next;
    }
    count == u64::from(statements.count)
        && slots == u64::from(statements.slots)
        && cursor.0 as usize == statements.words.len()
}

/// Whether the record of a `match` at `start` is one: a case whose arms
/// are of the constructors in their order, one branch for each
/// (`Branches::stand`), or the class of a quotient with its proof. A
/// block read from bytes is refused where one is not (`bytes.rs`).
/// O(the branches).
pub(crate) fn match_stands(extra: &[u32], start: usize) -> bool {
    let Some(case) = extra
        .get(start..)
        .and_then(|words| Case::read(words, 0, Offsets::NONE))
    else {
        return false;
    };
    match case.arms {
        crate::statements::Arms::Constructors { branches, .. } => branches.stand(),
        crate::statements::Arms::Quotient { .. } => true,
    }
}

/// The word of a kind that is not found yet: the unknown that stands
/// for it is the word after the binders. No frozen block holds it.
// tidy(constant): the kinds of a statement, and the kind that waits in the word of a binding
pub(crate) const WAITS: u32 = 4;

pub(crate) fn pack_kind(kind: Kind) -> u32 {
    match kind {
        Kind::Runs => 0,
        Kind::Erased => 1,
        Kind::Tracked => 2,
        Kind::Checked => 3,
    }
}

pub(crate) fn unpack_kind(word: u32) -> Kind {
    match word {
        0 => Kind::Runs,
        1 => Kind::Erased,
        2 => Kind::Tracked,
        _ => Kind::Checked,
    }
}

/// The mark and whether a binder is `constant`, in the low 3 bits and
/// the bit above them.
pub(crate) fn pack_mark(mark: Option<Class>, constant: bool) -> u32 {
    pack_class(mark) | u32::from(constant) << 3
}

/// The mark and whether the binder is `constant` in the low 4 bits;
/// above them zero for a written binder, one for a found one, and one
/// more than the word of a given default.
pub(crate) fn pack_mark_and_default(mark: Option<Class>, constant: bool, default: Default) -> u32 {
    let default = match default {
        Default::Written => 0,
        Default::Found => 1,
        Default::Given(term) => term.0.word() + 1,
    };
    with_default_word(pack_mark(mark, constant), default)
        .expect("a builder holds fewer terms than a node can name")
}

/// The word of the default in a packed binder: zero for a written one,
/// one for a found one, and one more than the word of a given one. The
/// one place that knows how many bits the mark takes.
pub(crate) fn default_word(packed: u32) -> u32 {
    packed >> 4
}

/// A packed binder whose default is given another word; none where the
/// word is past the 28 bits it has, which a block of so many terms is
/// refused for.
pub(crate) fn with_default_word(packed: u32, default: u32) -> Result<u32, TooLarge> {
    if default >= 1 << 28 {
        return Err(TooLarge);
    }
    Ok(packed & 15 | default << 4)
}

pub(crate) fn unpack_mark_and_default(word: u32, base: u32) -> (Option<Class>, bool, Default) {
    let default = match default_word(word) {
        0 => Default::Written,
        1 => Default::Found,
        given => Default::Given(Term(
            Id::from_word(given - 1).expect("a given default is a term"),
            base,
        )),
    };
    let (mark, constant) = unpack_mark(word);
    (mark, constant, default)
}

/// The mark and whether the binder is `constant`, as `pack_mark` wrote
/// them in the low 4 bits.
pub(crate) fn unpack_mark(word: u32) -> (Option<Class>, bool) {
    (unpack_class(word & 7), word & 8 != 0)
}

impl Store {
    pub(crate) fn new() -> Self {
        Self {
            nodes: Table::new(),
            extra: Vec::new(),
            imports: Vec::new(),
            names: Names::new(),
            members: Vec::new(),
            sites: 0,
            paths: Vec::new(),
            mentioned: Vec::new(),
            rules: Vec::new(),
            unknowns: Vec::new(),
            shared: false,
            site_words: Vec::new(),
            offsets: Vec::new(),
            offset_starts: Vec::new(),
        }
    }

    /// Where the sites of the children of a node start. O(1).
    pub(crate) fn offsets_of(&self, node: Id<Node>, base: u32) -> Offsets<'_> {
        match self.offset_starts.get(node.index()) {
            Some(&start) if start != 0 => Offsets {
                base,
                words: &self.offsets[start as usize - 1..],
            },
            _ => Offsets::NONE,
        }
    }

    /// The word of the site of a mention or of a sort, zero for none: in
    /// its node, or among the sites of a shared store at the start of
    /// the term.
    fn site_word(&self, node: Node, base: u32) -> u32 {
        if !self.shared {
            node.payload
        } else if node.payload != 0 {
            self.site_words[base as usize]
        } else {
            0
        }
    }

    pub(crate) fn form(&self, term: Term) -> Form<'_, Unknown> {
        let node = self.nodes[term.0];
        let start = node.payload as usize;
        let offsets = self.offsets_of(term.0, term.1);
        let term_at =
            |offset: usize, ordinal: usize| offsets.term(self.extra[start + offset], ordinal);
        match node.tag() {
            Tag::Variable => Form::Variable(crate::Index(node.payload)),
            Tag::Mention => Form::Mention(
                unpack_target(node.field()),
                Id::from_word(self.site_word(node, term.1)).map(Site),
            ),
            Tag::Sort => Form::Sort(
                unpack_class(node.field()),
                Id::from_word(self.site_word(node, term.1)).map(Site),
            ),
            Tag::Unknown => Form::Unknown {
                unknown: Unknown(node.payload),
                under: node.field() - self.unknowns[node.payload as usize],
            },
            Tag::Application => {
                let count = self.extra[start + 1] as usize;
                Form::Application {
                    function: Inferable::known(term_at(0, 0)),
                    arguments: Terms {
                        words: &self.extra[start + 2..start + 2 + count],
                        offsets: offsets.from(1),
                    },
                }
            }
            tag @ (Tag::FunctionType | Tag::Function) => {
                let count = head_count(self.extra[start]) as usize;
                let kind = match head_kind(self.extra[start]) {
                    WAITS => Kinded::Waits(Unknown(self.extra[start + 2 + 3 * count])),
                    stated => Kinded::Is(unpack_kind(stated)),
                };
                let binders = Binders {
                    words: &self.extra[start + 2..start + 2 + 3 * count],
                    offsets: offsets.from(1),
                };
                if tag == Tag::FunctionType {
                    Form::FunctionType {
                        kind,
                        binders,
                        result: term_at(1, 0),
                    }
                } else {
                    Form::Function {
                        kind,
                        binders,
                        body: term_at(1, 0),
                    }
                }
            }
            Tag::Sequence => {
                let (statements, result) = read_sequence(&self.extra, start, offsets)
                    .expect("a store holds the record of each sequence it has");
                Form::Sequence { statements, result }
            }
            Tag::Match => Form::Match(
                Case::read(&self.extra[start..], 0, offsets)
                    .expect("a store holds the record of each case it has"),
            ),
            Tag::TupleType => {
                let count = head_count(self.extra[start]) as usize;
                Form::TupleType {
                    binders: Binders {
                        words: &self.extra[start + 2..start + 2 + 3 * count],
                        offsets: offsets.from(1),
                    },
                }
            }
            Tag::Tuple => {
                let count = self.extra[start] as usize;
                Form::Tuple {
                    fields: Terms {
                        words: &self.extra[start + 1..start + 1 + count],
                        offsets,
                    },
                }
            }
            Tag::Projection => Form::Projection {
                value: Inferable::known(term_at(0, 0)),
                field: self.extra[start + 1],
            },
            Tag::Cast => Form::Cast {
                from: term_at(0, 0),
                to: term_at(1, 1),
                proof: Inferable::known(term_at(2, 2)),
                value: term_at(3, 3),
            },
            Tag::Ap => Form::Ap {
                family: Inferable::known(term_at(0, 0)),
                left: term_at(1, 1),
                right: term_at(2, 2),
                proof: Inferable::known(term_at(3, 3)),
            },
            Tag::Number => {
                let count = self.extra[start + 2] as usize;
                Form::Number {
                    type_: term_at(0, 0),
                    negative: self.extra[start + 1] != 0,
                    magnitude: &self.extra[start + 3..start + 3 + count],
                }
            }
            Tag::Offset => {
                let count = self.extra[start + 2] as usize;
                Form::Offset {
                    type_: term_at(0, 0),
                    rest: term_at(1, 1),
                    by: &self.extra[start + 3..start + 3 + count],
                }
            }
            Tag::List => {
                let count = self.extra[start + 1] as usize;
                Form::List {
                    type_: term_at(0, 0),
                    items: Terms {
                        words: &self.extra[start + 2..start + 2 + count],
                        offsets: offsets.from(1),
                    },
                }
            }
            Tag::Primitive => Form::Primitive {
                type_: term_at(0, 0),
                primitive: read_primitive(&self.extra, start, offsets)
                    .expect("a store holds the record of each primitive it has"),
            },
            Tag::Decided => {
                let words = start + 2;
                Form::Decided {
                    goal: term_at(0, 0),
                    locals: self.extra[start + 1],
                    certificate: &self.extra[words + 1..words + 1 + self.extra[words] as usize],
                }
            }
            Tag::Branch => unreachable!("a branch is no term"),
        }
    }

    pub(crate) fn branch(&self, branch: Branch) -> BranchForm<'_> {
        let start = self.nodes[branch.0].payload as usize;
        let offsets = self.offsets_of(branch.0, branch.1);
        let count = self.extra[start] as usize;
        let hypotheses = self.extra[start + 1] as usize;
        BranchForm {
            names: BranchNames {
                words: &self.extra[start + 3..start + 3 + count],
            },
            hypotheses: Terms {
                words: &self.extra[start + 3 + count..start + 3 + count + hypotheses],
                offsets: offsets.from(1),
            },
            body: offsets.term(self.extra[start + 2], 0),
        }
    }

    /// The free range of a term or of a branch.
    pub(crate) fn free_range(&self, node: Id<Node>) -> u32 {
        let node = self.nodes[node];
        match node.tag() {
            Tag::Mention | Tag::Sort => 0,
            Tag::Variable
            | Tag::Unknown
            | Tag::Application
            | Tag::FunctionType
            | Tag::Function
            | Tag::Branch
            | Tag::Sequence
            | Tag::TupleType
            | Tag::Tuple
            | Tag::Projection
            | Tag::Cast
            | Tag::Ap
            | Tag::Number
            | Tag::List
            | Tag::Offset
            | Tag::Decided
            | Tag::Primitive
            | Tag::Match => node.field(),
        }
    }

    /// The words of a node from where its parts start; none for a node
    /// that is whole in itself.
    pub(crate) fn words(&self, node: Node) -> &[u32] {
        match node.tag() {
            Tag::Variable | Tag::Mention | Tag::Sort | Tag::Unknown => &[],
            Tag::Application
            | Tag::FunctionType
            | Tag::Function
            | Tag::Branch
            | Tag::Sequence
            | Tag::TupleType
            | Tag::Tuple
            | Tag::Projection
            | Tag::Cast
            | Tag::Ap
            | Tag::Number
            | Tag::List
            | Tag::Offset
            | Tag::Decided
            | Tag::Primitive
            | Tag::Match => &self.extra[node.payload as usize..],
        }
    }

    /// What a site that is a path reads. O(log paths).
    pub(crate) fn path(&self, site: Site) -> Option<(Site, Site)> {
        let found = self
            .paths
            .binary_search_by_key(&site.0.word(), |path| path.0)
            .ok()?;
        let site_of = |word| Id::from_word(word).map(Site);
        site_of(self.paths[found].1).zip(site_of(self.paths[found].2))
    }

    pub(crate) fn mentioned_at(&self, site: Site) -> Option<Import> {
        match self.mentioned.get(site.index()) {
            Some(&slot) if slot != 0 => Some(Import(slot - 1)),
            _ => None,
        }
    }

    /// Notes the slot the mention at a site names.
    pub(crate) fn mention_at(&mut self, site: u32, import: Import) {
        let index = site as usize - 1;
        if self.mentioned.len() <= index {
            self.mentioned.resize(index + 1, 0);
        }
        self.mentioned[index] = import.0 + 1;
    }

    pub(crate) fn entry(&self, member: Member) -> Option<&Entry> {
        self.members.get(member.index())?.as_ref()
    }
}

/// What a builder and a block read alike.
macro_rules! read_store {
    () => {
        fn branch_form(&self, branch: Branch) -> BranchForm<'_> {
            self.store.branch(branch)
        }

        fn text(&self, name: luminus_structures::Name) -> &str {
            self.store.names.text(name)
        }

        fn free_range(&self, term: Term) -> crate::Depth {
            crate::Depth(self.store.free_range(term.0))
        }

        fn tag(&self, term: Term) -> crate::store::Tag {
            self.store.nodes[term.0].tag()
        }

        fn declaration(&self, member: Member) -> Option<Declaration> {
            self.store.entry(member).map(|entry| entry.declaration)
        }

        fn constructors(&self, former: Member) -> &[Member] {
            self.store
                .entry(former)
                .map_or(&[], |entry| &entry.constructors)
        }

        fn stated(&self, member: Member) -> Option<&crate::declaration::Stated> {
            self.store.entry(member).map(|entry| &entry.stated)
        }

        fn written(&self, member: Member) -> Option<crate::declaration::Written> {
            self.store.entry(member).map(|entry| entry.written)
        }

        fn of_site(&self, site: Site) -> crate::read::OfSite {
            crate::read::OfSite {
                path: self.store.path(site),
                mentioned: self.store.mentioned_at(site),
            }
        }
    };
}

pub(crate) use read_store;

impl Read for Block {
    type Unknown = crate::Never;

    fn solution(&self, unknown: crate::Never) -> Option<Term> {
        match unknown {}
    }

    fn form(&self, term: Term) -> Form<'_, crate::Never> {
        self.store
            .form(term)
            .with_unknown(|_| unreachable!("freezing refuses an unknown"))
    }

    read_store!();

    fn height(&self, member: Member) -> u32 {
        self.store.entry(member).map_or(0, |entry| entry.height)
    }

    fn defined(&self, site: Site) -> Option<&[crate::levels::Atom]> {
        self.levels.defined(site)
    }
}

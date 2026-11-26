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
//! | function, function type | free range | start | count and kind, body or result, then the type, the name, the mark with whether it is `constant` and what its default is, and the term of a given default or zero, of each binder (`BINDER`); in a builder, where the kind waits, then its unknown |
//! | branch | free range | start | count of names, count of hypotheses, body, names, then the type of each hypothesis |
//! | `match` | free range | start | scrutinee, motive, default branch or zero, the branch of the proof a quotient asks or zero, count, then the number of a constructor and its branch for each |
//! | sequence | free range | start | names bound, result, count, words of the statements, then each statement |
//! | tuple type | free range | start | as a function type, with no result |
//! | tuple | free range | start | count, fields |
//! | projection | free range | start | value, field |
//! | cast | free range | start | from, to, proof, value |
//! | ap | free range | start | family, left, right, proof |
//! | number | free range | start | type, whether it is negative, count, the words of its magnitude |
//! | list | free range | start | type, count, items |
//! | offset | free range | start | type, the value it is more than, count, the words of how much |
//! | decided | free range | start | goal, the count of its locals, count, the words of the certificate |
//!
//! A statement of a sequence starts with a word whose low two bits say
//! what it is. One that binds a name is five words: zero, its type, its
//! name, its mark with whether it is `constant`, its value. One that opens a value is the count of its
//! names above the two bits, the value, then the names. One that takes a
//! value apart by a constructor is the count of its names above the two
//! bits, the value, the number of the constructor, the default branch or
//! zero, the count of its hypotheses, the type of the sequence, the count
//! of the other branches,
//! those branches as in a `match`, the names, then the type of each
//! hypothesis. One that binds a join point is the count of the positions
//! its order lists above the two bits, its type, its name, one if it is
//! `unbounded` and zero otherwise, its function, then those
//! positions. The last names of a branch, and of such a statement, are
//! its hypotheses, and the type of each stands under the names before
//! it. So a sequence of n statements is one node and O(n)
//! words beside the other branches, and its statements are read in order,
//! each in O(1).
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
//! A number and a list are one node whatever their size: a numeral of n
//! bits is n/32 words, and a list of n items n words, read in a loop.
//! The forms of memory are new tags, and change none of these.

use std::sync::Arc;

use luminus_rules::Datum;
use luminus_structures::{ByteReader, ByteWriter, Damaged, Id, Names, OnDisk, Table};

use crate::block::Block;
use crate::form::{
    Binders, Branch, BranchForm, BranchNames, Branches, Class, Declaration, Default, Form, Kind,
    Kinded, Member, Offsets, Renaming, Site, Statements, Target, Term, Terms, Unknown,
};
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
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum)]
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
    Match = 8,
    Sequence = 9,
    TupleType = 10,
    Tuple = 11,
    Projection = 12,
    Cast = 13,
    Ap = 14,
    Number = 15,
    List = 16,
    Offset = 17,
    Decided = 18,
    Array = 19,
    Sized = 20,
    Field = 21,
    Cut = 22,
    Mend = 23,
}

impl Tag {
    /// How many tags there are: a table by tag holds as many.
    pub const COUNT: usize = Self::ALL.len();

    /// Every tag, by its number.
    pub const ALL: [Self; 24] = [
        Self::Variable,
        Self::Mention,
        Self::Sort,
        Self::Unknown,
        Self::Application,
        Self::FunctionType,
        Self::Function,
        Self::Branch,
        Self::Match,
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
        Self::Array,
        Self::Sized,
        Self::Field,
        Self::Cut,
        Self::Mend,
    ];
}

/// The first word of a statement of a sequence and of a node that
/// binds names: a count above three bits that say what it is, the kind
/// of a statement (`BIND`, `OPEN`, `TAKE`, `JOIN`) or of a function type. These are
/// the one encoder and the one decoder of that word.
pub(crate) fn head_word(count: u32, kind: u32) -> u32 {
    debug_assert!(kind < 8, "three bits say what the node is");
    count << 3 | kind
}

pub(crate) fn head_count(word: u32) -> u32 {
    word >> 3
}

pub(crate) fn head_kind(word: u32) -> u32 {
    word & 0b111
}

/// The low two bits of the first word of a statement of a sequence.
pub(crate) const BIND: u32 = 0;
pub(crate) const OPEN: u32 = 1;
pub(crate) const TAKE: u32 = 2;
pub(crate) const JOIN: u32 = 3;

/// The fourth word of a join point: how it ends. A label's head counts
/// its parameters, whose names follow, where another's counts its order.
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
    Take,
    Join,
}

pub(crate) fn statement_kind(word: u32) -> StatementKind {
    match head_kind(word) {
        BIND => StatementKind::Bind,
        OPEN => StatementKind::Open,
        TAKE => StatementKind::Take,
        _ => StatementKind::Join,
    }
}

/// The free range of a node: its field, but for a mention and a sort,
/// whose field is no range and which are closed.
pub(crate) fn range_of(node: Node) -> u32 {
    match node.tag() {
        Tag::Mention | Tag::Sort => 0,
        _ => node.field(),
    }
}

/// The greatest value of the field of a node: a block has fewer
/// members and imports than this, and no term of it stands under more
/// binders.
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
#[derive(Clone, PartialEq, Eq, Hash, Debug, OnDisk)]
pub(crate) struct Entry {
    pub(crate) declaration: Declaration,
    pub(crate) constructors: Vec<Member>,
    pub(crate) height: u32,
    pub(crate) written: crate::form::Written,
    pub(crate) stated: crate::form::Stated,
}

pub(crate) struct Store {
    pub(crate) nodes: Table<Node>,
    pub(crate) extra: Vec<u32>,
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

impl Store {
    /// Writes a frozen store, each import as the number `import` gives
    /// the block it names.
    pub(crate) fn write(&self, out: &mut ByteWriter, import: &dyn Fn(&Arc<Block>) -> u32) {
        let Self {
            nodes,
            extra,
            imports,
            names,
            members,
            sites,
            paths,
            mentioned,
            rules,
            unknowns,
            shared,
            site_words,
            offsets,
            offset_starts,
        } = self;
        nodes.write(out);
        extra.write(out);
        out.count(imports.len());
        for (block, member) in imports {
            import(block).write(out);
            member.write(out);
        }
        names.write(out);
        members.write(out);
        sites.write(out);
        paths.write(out);
        mentioned.write(out);
        rules.write(out);
        unknowns.write(out);
        shared.write(out);
        site_words.write(out);
        offsets.write(out);
        offset_starts.write(out);
    }

    /// Reads what `write` wrote, each import from the block of its number
    /// in `blocks`.
    pub(crate) fn read(input: &mut ByteReader<'_>, blocks: &[Arc<Block>]) -> Result<Self, Damaged> {
        let nodes = OnDisk::read(input)?;
        let extra = OnDisk::read(input)?;
        let mut imports = Vec::new();
        for _ in 0..input.count()? {
            let block = blocks
                .get(u32::read(input)? as usize)
                .ok_or(Damaged("an import of a block not read before it"))?;
            imports.push((Arc::clone(block), Member::read(input)?));
        }
        Ok(Self {
            nodes,
            extra,
            imports,
            names: OnDisk::read(input)?,
            members: OnDisk::read(input)?,
            sites: OnDisk::read(input)?,
            paths: OnDisk::read(input)?,
            mentioned: OnDisk::read(input)?,
            rules: OnDisk::read(input)?,
            unknowns: OnDisk::read(input)?,
            shared: OnDisk::read(input)?,
            site_words: OnDisk::read(input)?,
            offsets: OnDisk::read(input)?,
            offset_starts: OnDisk::read(input)?,
        })
    }
}

/// A node read back must have a tag a node has.
impl OnDisk for Node {
    fn write(&self, out: &mut ByteWriter) {
        self.head.write(out);
        self.payload.write(out);
    }
    fn read(input: &mut ByteReader<'_>) -> Result<Self, Damaged> {
        let head = u32::read(input)?;
        if (head & 0xff) as usize >= Tag::ALL.len() {
            return Err(Damaged("a node of no tag"));
        }
        Ok(Self {
            head,
            payload: u32::read(input)?,
        })
    }
}

pub(crate) fn pack_target(target: Target) -> u32 {
    match target {
        Target::Own(member) => member.0 << 1,
        Target::Imported(import) => import.0 << 1 | 1,
    }
}

fn unpack_target(field: u32) -> Target {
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

/// The word of a kind that is not found yet: the unknown that stands
/// for it is the word after the binders. No frozen block holds it.
pub(crate) const WAITS: u32 = 4;

pub(crate) fn pack_kind(kind: Kind) -> u32 {
    match kind {
        Kind::Runs => 0,
        Kind::Erased => 1,
        Kind::Tracked => 2,
        Kind::Checked => 3,
    }
}

fn unpack_kind(word: u32) -> Kind {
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

/// The words of a binder of a function, a function type or a tuple type:
/// its type, its name, its mark with whether it is `constant` and what
/// its default is (`pack_default`), and the term of a given default, or
/// zero. A default is a part of the node, as the type is.
pub(crate) const BINDER: usize = 4;

/// The last two words of a binder: the mark and whether it is `constant`
/// in the low 4 bits, above them zero for a written default, one for a
/// found one and two for a given one; then the word of a given default,
/// or zero.
pub(crate) fn pack_default(mark: Option<Class>, constant: bool, default: Default) -> [u32; 2] {
    let packed = pack_mark(mark, constant);
    match default {
        Default::Written => [packed, 0],
        Default::Found => [packed | 1 << 4, 0],
        Default::Given(term) => [packed | 2 << 4, term.0.word()],
    }
}

/// The mark, whether the binder is `constant` and its default, from the
/// last two words of a binder, as `pack_default` wrote them; `given`
/// reads the term of a given default from its word.
pub(crate) fn unpack_default(
    [packed, word]: [u32; 2],
    given: impl FnOnce(u32) -> Term,
) -> (Option<Class>, bool, Default) {
    let default = match packed >> 4 {
        0 => Default::Written,
        1 => Default::Found,
        _ => Default::Given(given(word)),
    };
    let (mark, constant) = unpack_mark(packed);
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
        if node.tag() == Tag::Unknown {
            let scope = self.unknowns[node.payload as usize];
            return Form::Unknown {
                unknown: Unknown(node.payload),
                renaming: Renaming::prefix(scope, node.field() - scope),
            };
        }
        decode(
            node,
            self.words(node),
            self.offsets_of(term.0, term.1),
            match node.tag() {
                Tag::Mention | Tag::Sort => self.site_word(node, term.1),
                _ => 0,
            },
            Unknown,
        )
    }

    pub(crate) fn branch(&self, branch: Branch) -> BranchForm<'_> {
        let node = self.nodes[branch.0];
        decode_branch(self.words(node), self.offsets_of(branch.0, branch.1))
    }

    /// The free range of a term or of a branch.
    pub(crate) fn free_range(&self, node: Id<Node>) -> u32 {
        range_of(self.nodes[node])
    }

    /// The words of a node from where its parts start; none for a node
    /// that is whole in itself.
    pub(crate) fn words(&self, node: Node) -> &[u32] {
        match node.tag() {
            Tag::Variable | Tag::Mention | Tag::Sort | Tag::Unknown => &[],
            _ => &self.extra[node.payload as usize..],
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

        fn free_range(&self, term: Term) -> u32 {
            self.store.free_range(term.0)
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

        fn stated(&self, member: Member) -> Option<&crate::form::Stated> {
            self.store.entry(member).map(|entry| &entry.stated)
        }

        fn written(&self, member: Member) -> Option<crate::form::Written> {
            self.store.entry(member).map(|entry| entry.written)
        }

        fn of_site(&self, site: Site) -> crate::form::OfSite {
            crate::form::OfSite {
                path: self.store.path(site),
                mentioned: self.store.mentioned_at(site),
            }
        }
    };
}

pub(crate) use read_store;

impl Read for Block {
    type Unknown = crate::Never;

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

/// The form of a node, its words from where its parts start being
/// `extra`, the sites of its children starting at `offsets`, and its own
/// site `site` where it is a mention or a sort: the one reading of the
/// layout, for every store that holds it (a builder, a block, the store
/// of terms that grows). An unknown each store reads itself; `kind`
/// reads the word of a kind that waits (`waiting_kind`).
pub(crate) fn decode<'t, U>(
    node: Node,
    extra: &'t [u32],
    offsets: Offsets<'t>,
    site: u32,
    waiting_kind: impl FnOnce(u32) -> U,
) -> Form<'t, U> {
    let term_at = |offset: usize, ordinal: usize| offsets.term(extra[offset], ordinal);
    match node.tag() {
        Tag::Variable => Form::Variable(node.payload),
        Tag::Mention => Form::Mention(unpack_target(node.field()), Id::from_word(site).map(Site)),
        Tag::Sort => Form::Sort(unpack_class(node.field()), Id::from_word(site).map(Site)),
        Tag::Application => {
            let count = extra[1] as usize;
            Form::Application {
                function: term_at(0, 0),
                arguments: Terms {
                    words: &extra[2..2 + count],
                    offsets: offsets.from(1),
                },
            }
        }
        tag @ (Tag::FunctionType | Tag::Function) => {
            let count = head_count(extra[0]) as usize;
            let kind = match head_kind(extra[0]) {
                WAITS => Kinded::Waits(waiting_kind(extra[2 + BINDER * count])),
                stated => Kinded::Is(unpack_kind(stated)),
            };
            let binders = Binders {
                words: &extra[2..2 + BINDER * count],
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
        Tag::Match => {
            let count = extra[4] as usize;
            Form::Match {
                scrutinee: term_at(0, 0),
                motive: offsets.branch(extra[1], 1).expect("a match has a motive"),
                branches: Branches {
                    words: &extra[5..5 + 2 * count],
                    offsets: offsets.from(4),
                    stride: 1,
                },
                default: offsets.branch(extra[2], 2),
                respects: offsets.branch(extra[3], 3),
            }
        }
        Tag::Sequence => Form::Sequence {
            statements: Statements {
                words: &extra[4..4 + extra[3] as usize],
                count: extra[2],
                slots: extra[0],
                offsets: offsets.from(1),
            },
            result: term_at(1, 0),
        },
        Tag::TupleType => {
            let count = head_count(extra[0]) as usize;
            Form::TupleType {
                binders: Binders {
                    words: &extra[2..2 + BINDER * count],
                    offsets: offsets.from(1),
                },
            }
        }
        Tag::Tuple => {
            let count = extra[0] as usize;
            Form::Tuple {
                fields: Terms {
                    words: &extra[1..1 + count],
                    offsets,
                },
            }
        }
        Tag::Projection => Form::Projection {
            value: term_at(0, 0),
            field: extra[1],
        },
        Tag::Cut => Form::Cut {
            access: term_at(0, 0),
            pieces: term_at(1, 1),
        },
        Tag::Mend => {
            let count = extra[2] as usize;
            Form::Mend {
                type_: term_at(0, 0),
                shell: term_at(1, 1),
                pieces: Terms {
                    words: &extra[3..3 + count],
                    offsets: offsets.from(2),
                },
            }
        }
        Tag::Field => Form::Field {
            at: term_at(0, 0),
            type_: term_at(1, 1),
            field: extra[2],
        },
        Tag::Cast => Form::Cast {
            from: term_at(0, 0),
            to: term_at(1, 1),
            proof: term_at(2, 2),
            value: term_at(3, 3),
        },
        Tag::Ap => Form::Ap {
            family: term_at(0, 0),
            left: term_at(1, 1),
            right: term_at(2, 2),
            proof: term_at(3, 3),
        },
        Tag::Number => {
            let count = extra[2] as usize;
            Form::Number {
                type_: term_at(0, 0),
                negative: extra[1] != 0,
                magnitude: &extra[3..3 + count],
            }
        }
        Tag::Offset => {
            let count = extra[2] as usize;
            Form::Offset {
                type_: term_at(0, 0),
                rest: term_at(1, 1),
                by: &extra[3..3 + count],
            }
        }
        Tag::List => {
            let count = extra[1] as usize;
            Form::List {
                type_: term_at(0, 0),
                items: Terms {
                    words: &extra[2..2 + count],
                    offsets: offsets.from(1),
                },
            }
        }
        Tag::Array => {
            let head = extra[2];
            let count = (head >> 1) as usize;
            Form::Array {
                type_: term_at(0, 0),
                cells: term_at(1, 1),
                items: Terms {
                    words: &extra[3..3 + count],
                    offsets: offsets.from(2),
                },
                repeated: head & 1 != 0,
            }
        }
        Tag::Sized => Form::Sized {
            type_: term_at(0, 0),
            cells: term_at(1, 1),
            length: term_at(2, 2),
            statement: term_at(3, 3),
        },
        Tag::Decided => {
            let words = 2;
            Form::Decided {
                goal: term_at(0, 0),
                locals: extra[1],
                certificate: &extra[words + 1..words + 1 + extra[words] as usize],
            }
        }
        Tag::Unknown => unreachable!("each store reads an unknown itself"),
        Tag::Branch => unreachable!("a branch is no term"),
    }
}

/// The form of a branch whose words are `extra`, as `decode` reads a
/// term.
pub(crate) fn decode_branch<'t>(extra: &'t [u32], offsets: Offsets<'t>) -> BranchForm<'t> {
    let count = extra[0] as usize;
    let hypotheses = extra[1] as usize;
    BranchForm {
        names: BranchNames {
            words: &extra[3..3 + count],
        },
        hypotheses: Terms {
            words: &extra[3 + count..3 + count + hypotheses],
            offsets: offsets.from(1),
        },
        body: offsets.term(extra[2], 0),
    }
}

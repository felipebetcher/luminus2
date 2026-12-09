//! A frozen block as bytes, and back.
//!
//! A block holds no number of the run but the blocks it imports
//! (`block.rs`), so its bytes are its tables as they stand, word for
//! word, and each import as the number its writer gives it: whoever
//! writes a block says how another run finds each block it imports, and
//! whoever reads it gives that block back. What a block states of its
//! levels is not written, nor the paths named for it, past every site
//! the terms write.
//!
//! The bytes are words of 32 bits, little-endian. They begin with
//! `FORMAT`, and a reader of another format gives `Unreadable`. A table
//! is its length and then its words; a text is its length in bytes and
//! then its bytes, padded to a word. The tables come in the order of
//! `Store`, then the names, the imports and the members. A member is a
//! word that says whether it is declared, then its entry: its
//! declaration, its constructors, its height, where it was written and
//! what the block states of it, each field in the order of its type.
//!
//! Bytes are read as this format wrote them: whoever keeps them gives
//! back exactly the bytes it was given, or none (`luminus_cache`), under
//! a key that holds the format. So reading checks the framing (the
//! format, each length, each tag, and each member, import, node and
//! site an entry or a table names), which is what a writer of another
//! version would get wrong first, and not each record of a node against
//! its form, but a primitive's, whose form holds its parts by name
//! (`store.rs`, `read_primitive`), and a sequence's and a `match`'s,
//! whose forms hold each statement and the record of a case
//! (`sequence_stands`). What the terms say is the rules' to check.
//!
//! Time and space: O(the words of the block) each way.

use std::num::{NonZeroU32, NonZeroU64};
use std::sync::Arc;

use luminus_structures::{Id, Table};

use crate::block::Block;
use crate::declaration::{
    Acts, Class, Declaration, Holds, Log, Measure, Polarities, Stated, Termination, Written,
};
use crate::handles::{ConstructorNumber, Import, Member, Offsets, Target, Term};
use crate::known::{
    FractionLaw, Instruction, Judgment, Known, ListFunction, Memory, NumberOf, Operation, RepWord,
    Table as Laid, TagWidth,
};
use crate::levels::Levels;
use crate::store::{
    Entry, Node, Store, Tag, match_stands, pack_target, read_primitive, sequence_stands,
    unpack_target,
};

/// The format of the bytes. It changes whenever what a block holds, or
/// how it is written, changes.
// tidy(constant): a mark: the format of a block as bytes, and the word of an observation in it
const FORMAT: u32 = 21;

/// The word of `Instruction::Observation`, past the words of a
/// sequential instruction, `2` and the address's binder.
// tidy(constant): a mark: the format of a block as bytes, and the word of an observation in it
const OBSERVATION: u32 = 2 + u8::MAX as u32 + 1;

/// Bytes that are no block of this format.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Unreadable;

impl Block {
    /// The bytes of the block, each block it imports written as the
    /// number `import` gives it. O(the words of the block).
    #[must_use]
    pub fn to_bytes(&self, mut import: impl FnMut(&Arc<Block>, Member) -> u32) -> Vec<u8> {
        let store = &self.store;
        let mut out = Out {
            bytes: Vec::new(),
            beside: None,
        };
        out.word(FORMAT);
        out.word(store.nodes.len() as u32);
        for index in 0..store.nodes.len() {
            let node = store.nodes[Id::from_index(index)];
            out.word(node.head);
            out.word(node.payload);
        }
        out.table(&store.extra);
        out.word(self.written);
        let paths = self.written_paths();
        out.word(paths.len() as u32);
        for &(site, parent, inner) in paths {
            out.words(&[site, parent, inner]);
        }
        out.table(&store.mentioned);
        out.word(store.rules.len() as u32);
        for rule in &store.rules {
            out.term(*rule);
        }
        out.table(&store.site_words);
        out.table(&store.offsets);
        out.table(&store.offset_starts);
        let (text, ends) = store.names.written();
        out.text(text);
        out.table(ends);
        out.word(store.imports.len() as u32);
        for (block, member) in &store.imports {
            out.word(import(block, *member));
        }
        out.word(store.members.len() as u32);
        for entry in &store.members {
            match entry {
                None => out.word(0),
                Some(entry) => {
                    out.word(1);
                    out.entry(entry);
                }
            }
        }
        out.bytes
    }

    /// The block the bytes are, each import the block and the member
    /// `import` gives for its number. O(the words of the block).
    ///
    /// # Errors
    ///
    /// Where the bytes are of another format, are cut short, or hold
    /// what no block holds, and where `import` gives none.
    pub fn from_bytes(
        bytes: &[u8],
        mut import: impl FnMut(u32) -> Option<(Arc<Block>, Member)>,
    ) -> Result<Block, Unreadable> {
        if !bytes.len().is_multiple_of(4) {
            return Err(Unreadable);
        }
        let words: Vec<u32> = bytes
            .as_chunks::<4>()
            .0
            .iter()
            .map(|word| u32::from_le_bytes(*word))
            .collect();
        let mut from = In {
            words: &words,
            at: 0,
            members: 0,
            imports: 0,
            names: 0,
        };
        if from.word()? != FORMAT {
            return Err(Unreadable);
        }
        let mut store = Store::new();
        store.shared = true;
        let nodes = from.length()?;
        let mut table = Table::new();
        for _ in 0..nodes {
            let node = Node {
                head: from.word()?,
                payload: from.word()?,
            };
            if (node.head & 0xff) as usize >= Tag::ALL.len() {
                return Err(Unreadable);
            }
            // A frozen block holds no unknown.
            if node.tag() == Tag::Unknown {
                return Err(Unreadable);
            }
            table.push(node);
        }
        store.nodes = table;
        store.extra = from.table()?;
        // A primitive's form reads its parts by name, and a sequence's
        // its statements and its end.
        for index in 0..store.nodes.len() {
            let node = store.nodes[Id::from_index(index)];
            let start = node.payload as usize;
            let stands = match node.tag() {
                Tag::Primitive => read_primitive(&store.extra, start, Offsets::NONE).is_some(),
                Tag::Sequence => sequence_stands(&store.extra, start),
                Tag::Match => match_stands(&store.extra, start),
                Tag::Variable
                | Tag::Mention
                | Tag::Sort
                | Tag::Unknown
                | Tag::Application
                | Tag::FunctionType
                | Tag::Function
                | Tag::Branch
                | Tag::TupleType
                | Tag::Tuple
                | Tag::Projection
                | Tag::Cast
                | Tag::Ap
                | Tag::Number
                | Tag::List
                | Tag::Offset
                | Tag::Decided => true,
            };
            if !stands {
                return Err(Unreadable);
            }
        }
        store.sites = from.word()?;
        let paths = from.length()?;
        for _ in 0..paths {
            let path = (from.word()?, from.word()?, from.word()?);
            if path.0 == 0 || path.0 > store.sites {
                return Err(Unreadable);
            }
            store.paths.push(path);
        }
        store.mentioned = from.table()?;
        let rules = from.length()?;
        for _ in 0..rules {
            let rule = from.term(nodes)?;
            store.rules.push(rule);
        }
        store.site_words = from.table()?;
        store.offsets = from.table()?;
        store.offset_starts = from.table()?;
        let text = from.text()?;
        let ends = from.table()?;
        let mut start = 0usize;
        for &end in &ends {
            let end = end as usize;
            let name = text.get(start..end).ok_or(Unreadable)?;
            if store.names.name(name).index() + 1 != store.names.written().1.len() {
                return Err(Unreadable);
            }
            start = end;
        }
        if start != text.len() {
            return Err(Unreadable);
        }
        from.names = u32::try_from(ends.len()).map_err(|_| Unreadable)?;
        let imports = from.length()?;
        for _ in 0..imports {
            let number = from.word()?;
            store.imports.push(import(number).ok_or(Unreadable)?);
        }
        from.imports = imports;
        let members = from.length()?;
        from.members = members;
        for _ in 0..members {
            let entry = match from.word()? {
                0 => None,
                1 => Some(from.entry(nodes)?),
                _ => return Err(Unreadable),
            };
            store.members.push(entry);
        }
        if from.at != words.len() {
            return Err(Unreadable);
        }
        if store.mentioned.iter().any(|&slot| slot > imports) {
            return Err(Unreadable);
        }
        let path_sites = store
            .paths
            .iter()
            .map(|&(site, parent, inner)| ((parent, inner), site))
            .collect();
        Ok(Block {
            written: store.sites,
            store,
            levels: Levels::default(),
            path_sites,
        })
    }
}

/// The words being written: of a whole block, or of what a member is
/// beside its terms, each import given its number.
struct Out<'i> {
    bytes: Vec<u8>,
    beside: Option<&'i mut dyn FnMut(Import) -> u32>,
}

impl Out<'_> {
    fn word(&mut self, word: u32) {
        self.bytes.extend_from_slice(&word.to_le_bytes());
    }

    fn words(&mut self, words: &[u32]) {
        for &word in words {
            self.word(word);
        }
    }

    fn table(&mut self, words: &[u32]) {
        self.word(words.len() as u32);
        self.words(words);
    }

    fn text(&mut self, text: &str) {
        self.word(text.len() as u32);
        self.bytes.extend_from_slice(text.as_bytes());
        while !self.bytes.len().is_multiple_of(4) {
            self.bytes.push(0);
        }
    }

    /// A term, which what a member is beside its terms leaves out.
    fn term(&mut self, term: Term) {
        if self.beside.is_none() {
            self.word(term.0.word());
            self.word(term.1);
        }
    }

    fn flag(&mut self, flag: bool) {
        self.word(u32::from(flag));
    }

    /// A number of 64 bits, as two words, the low one first.
    fn wide(&mut self, value: u64) {
        self.bytes.extend_from_slice(&value.to_le_bytes());
    }

    fn target(&mut self, target: Target) {
        match (target, &mut self.beside) {
            (Target::Imported(import), Some(number)) => {
                let number = number(import);
                self.words(&[1, number]);
            }
            (Target::Own(member), Some(_)) => self.words(&[0, member.0]),
            (_, None) => self.word(pack_target(target)),
        }
    }

    fn entry(&mut self, entry: &Entry) {
        let Entry {
            declaration,
            constructors,
            height,
            written,
            stated,
        } = entry;
        self.declaration(*declaration);
        self.word(constructors.len() as u32);
        for constructor in constructors {
            self.word(constructor.0);
        }
        self.word(*height);
        let Written { declared, defined } = *written;
        self.words(&[declared, defined]);
        self.stated(stated);
    }

    fn declaration(&mut self, declaration: Declaration) {
        match declaration {
            Declaration::Declared { type_ } => {
                self.word(0);
                self.term(type_);
            }
            Declaration::Definition { type_, body } => {
                self.word(1);
                self.term(type_);
                self.term(body);
            }
            Declaration::External {
                type_,
                mark,
                variadic,
                polarities,
                depth,
                on_values,
                failed,
            } => {
                self.word(2);
                self.term(type_);
                self.word(class_word(mark));
                self.word(variadic.map_or(0, |variadic| variadic + 1));
                let Polarities(bits) = polarities;
                self.wide(bits);
                self.word(depth.map_or(0, |depth| u32::from(depth) + 1));
                self.word(u32::from(on_values) | u32::from(failed.is_some()) << 1);
            }
            Declaration::Former {
                type_,
                parameters,
                tag,
            } => {
                self.word(3);
                self.term(type_);
                self.word(parameters);
                self.word(match tag {
                    None => 0,
                    Some(TagWidth::U8) => 1,
                    Some(TagWidth::U16) => 2,
                    Some(TagWidth::U32) => 3,
                    Some(TagWidth::U64) => 4,
                });
            }
            Declaration::Constructor {
                type_,
                former,
                number,
                name,
            } => {
                self.word(4);
                self.term(type_);
                self.word(former.0);
                self.word(number.0);
                self.word(name.map_or(0, luminus_structures::Name::word));
            }
            Declaration::StaticCell { type_, call } => {
                self.word(5);
                self.term(type_);
                self.term(call);
            }
        }
    }

    fn stated(&mut self, stated: &Stated) {
        let Stated {
            acts,
            termination,
            known,
            gives_proof,
            budget,
            only_when_closed,
            names_no_value,
            logs,
        } = stated;
        self.word(match acts {
            Acts::No => 0,
            Acts::Yes { rank } => rank.get(),
        });
        match termination {
            None => self.word(0),
            Some(Termination {
                closed,
                order,
                holds,
            }) => {
                self.word(1);
                self.word(*closed);
                self.word(order.len() as u32);
                for measure in order {
                    match *measure {
                        Measure::Parameter(position) => self.words(&[0, position]),
                        Measure::Rank(rank) => self.words(&[1, rank]),
                    }
                }
                self.word(holds.len() as u32);
                for Holds { at, through } in holds {
                    self.table(at);
                    match through {
                        None => self.word(0),
                        Some((target, from)) => {
                            self.word(1);
                            self.target(*target);
                            self.table(from);
                        }
                    }
                }
            }
        }
        match known {
            None => self.word(0),
            Some(known) => {
                self.word(1);
                self.known(*known);
            }
        }
        self.flag(*gives_proof);
        self.wide(budget.map_or(0, NonZeroU64::get));
        self.flag(*only_when_closed);
        self.flag(*names_no_value);
        self.word(logs.len() as u32);
        for log in logs {
            self.word(log.binder);
            self.target(log.monoid);
        }
    }

    // tidy(decides known_quotient): the role read back from the bytes of a block
    fn known(&mut self, known: Known) {
        match known {
            Known::Unit => self.word(0),
            Known::Empty => self.word(1),
            Known::Equal { unit, empty } => {
                self.word(2);
                self.target(unit);
                self.target(empty);
            }
            Known::Equivalent => self.word(3),
            Known::Quotient { equivalent } => {
                self.word(4);
                self.target(equivalent);
            }
            Known::Judged(judgment) => {
                self.word(5);
                self.word(judgment_word(judgment));
            }
            Known::Instance { judgment, former } => {
                self.word(6);
                self.word(judgment_word(judgment));
                self.target(former);
            }
            Known::Depth { natural } => {
                self.word(7);
                self.target(natural);
            }
            Known::Nodes { natural } => {
                self.word(8);
                self.target(natural);
            }
            Known::Obligations { list } => {
                self.word(49);
                self.target(list);
            }
            Known::Waited { obligations } => {
                self.word(57);
                self.target(obligations);
            }
            Known::Former {
                table,
                memory,
                cells,
            } => {
                self.word(9);
                self.word(match table {
                    None => 0,
                    Some(Laid::Byte) => 1,
                    Some(Laid::Address) => 2,
                    Some(Laid::Array) => 3,
                    Some(Laid::Unaligned) => 4,
                    Some(Laid::Float) => 5,
                    Some(Laid::Vector { .. }) => 6,
                });
                if let Some(Laid::Vector { count }) = table {
                    self.target(count);
                }
                self.word(match memory {
                    None => 0,
                    Some(Memory::Pointer) => 1,
                    Some(Memory::Access) => 2,
                    Some(Memory::Shell) => 3,
                });
                match cells {
                    None => self.word(0),
                    Some([list, content]) => {
                        self.word(1);
                        self.target(list);
                        self.target(content);
                    }
                }
            }
            Known::Allocates => self.word(10),
            Known::StaticAddress => self.word(11),
            Known::AtOffset => self.word(12),
            Known::Retype => self.word(46),
            Known::WithAddress => self.word(61),
            Known::Outer => self.word(13),
            Known::Packing { packs, unaligned } => {
                self.word(14);
                self.flag(packs);
                self.target(unaligned);
            }
            Known::FromBits { bits_of } => {
                self.word(15);
                self.target(bits_of);
            }
            Known::Layout => self.word(16),
            Known::Rep { layout } => {
                self.word(17);
                self.target(layout);
            }
            Known::RepWord { word, rep } => {
                self.word(18);
                self.word(rep_word(word));
                self.target(rep);
            }
            Known::Computes { equal } => {
                self.word(19);
                self.target(equal);
            }
            Known::Gives => self.word(20),
            Known::Natural => self.word(21),
            Known::Integer { natural } => {
                self.word(22);
                self.target(natural);
            }
            Known::List => self.word(23),
            Known::Content => self.word(24),
            Known::ListFunction {
                function,
                list,
                natural,
            } => {
                self.word(62);
                self.word(match function {
                    ListFunction::Take => 0,
                    ListFunction::Drop => 1,
                    ListFunction::Length => 2,
                    ListFunction::Replicate => 3,
                });
                self.target(list);
                self.target(natural);
            }
            Known::Whole => self.word(59),
            Known::SizeOf => self.word(60),
            Known::ArrayLength => self.word(26),
            Known::Fractional => self.word(45),
            Known::Divisible => self.word(47),
            Known::Shelled => self.word(48),
            Known::StaticCell => self.word(50),
            Known::Effects => self.word(51),
            Known::Progressed => self.word(58),
            Known::Event => self.word(52),
            Known::Exited => self.word(53),
            Known::Result => self.word(54),
            Known::Mask { first, bound } => {
                self.word(55);
                self.target(first);
                self.target(bound);
            }
            Known::Device => self.word(56),
            Known::Frame => self.word(27),
            Known::EndCell => self.word(28),
            Known::Held => self.word(29),
            Known::Sign => self.word(30),
            Known::Width => self.word(31),
            Known::FixedInteger { sign, width } => {
                self.word(32);
                self.target(sign);
                self.target(width);
            }
            Known::Part => self.word(33),
            Known::Rational => self.word(34),
            Known::Fraction {
                of,
                top,
                bottom,
                signed,
            } => {
                self.word(35);
                self.target(of);
                self.target(top);
                self.target(bottom);
                self.flag(signed);
            }
            Known::FractionLaw { law, of } => {
                self.word(36);
                match law {
                    FractionLaw::BottomPositive => self.word(0),
                    FractionLaw::TopPositive => self.word(1),
                    FractionLaw::KeepsRatio { above } => self.word(2 + u32::from(above)),
                    FractionLaw::OneSpelling => self.word(4),
                }
                self.target(of);
            }
            Known::Operation { operation, of } => {
                self.word(37);
                self.operation(operation);
                self.target(of);
            }
            Known::NumberOf { number, of } => {
                self.word(38);
                match number {
                    NumberOf::Natural { fixed } => {
                        self.word(0);
                        self.target(fixed);
                    }
                    NumberOf::Integer { fixed } => {
                        self.word(1);
                        self.target(fixed);
                    }
                    NumberOf::Bits => self.word(2),
                }
                self.target(of);
            }
            Known::View => self.word(39),
            Known::ViewOf { view, former } => {
                self.word(40);
                self.target(view);
                self.target(former);
            }
            Known::Opened => self.word(41),
            Known::Instruction(instruction) => {
                self.word(42);
                match instruction {
                    Instruction::Resolution => self.word(0),
                    Instruction::Atomic => self.word(1),
                    Instruction::Sequential { at } => self.word(2 + u32::from(at)),
                    Instruction::Observation => self.word(OBSERVATION),
                }
            }
            Known::Lane => self.word(43),
            Known::VectorLiteral => self.word(44),
        }
    }

    fn operation(&mut self, operation: Operation) {
        match operation {
            Operation::Sum => self.word(0),
            Operation::Difference => self.word(1),
            Operation::SignedDifference { integer } => {
                self.word(2);
                self.target(integer);
            }
            Operation::Negation => self.word(3),
            Operation::Product { sum } => {
                self.word(4);
                self.target(sum);
            }
            Operation::Half => self.word(5),
            Operation::Quotient => self.word(6),
            Operation::Remainder => self.word(7),
            Operation::FlooredQuotient => self.word(8),
            Operation::Modulo => self.word(9),
            Operation::Minimum => self.word(10),
            Operation::Maximum => self.word(11),
            Operation::Inverse => self.word(12),
            Operation::PowerOfTwo { sum } => {
                self.word(13);
                self.target(sum);
            }
            Operation::QuotientCount => self.word(14),
            Operation::RemainderCount => self.word(15),
            Operation::LessOrEqual { unit, empty } => {
                self.word(16);
                self.target(unit);
                self.target(empty);
            }
            Operation::Less => self.word(17),
        }
    }
}

fn class_word(class: Option<Class>) -> u32 {
    crate::store::pack_class(class)
}

fn judgment_word(judgment: Judgment) -> u32 {
    match judgment {
        Judgment::Objective => 0,
        Judgment::Splits => 1,
        Judgment::Capturable => 2,
        Judgment::NoSize => 3,
        Judgment::Plain => 4,
        Judgment::NoMask => 5,
        Judgment::Depth => 6,
        Judgment::OneValue => 7,
    }
}

const JUDGMENTS: [Judgment; 8] = [
    Judgment::Objective,
    Judgment::Splits,
    Judgment::Capturable,
    Judgment::NoSize,
    Judgment::Plain,
    Judgment::NoMask,
    Judgment::Depth,
    Judgment::OneValue,
];

fn rep_word(word: RepWord) -> u32 {
    match word {
        RepWord::Cells => 0,
        RepWord::Integer => 1,
        RepWord::Address => 2,
    }
}

const REP_WORDS: [RepWord; 3] = [RepWord::Cells, RepWord::Integer, RepWord::Address];

/// The words being read, and how many members and imports a target may
/// name.
struct In<'w> {
    words: &'w [u32],
    at: usize,
    members: u32,
    imports: u32,
    /// How many names the table holds, which a constructor's name is
    /// one of.
    names: u32,
}

impl In<'_> {
    fn word(&mut self) -> Result<u32, Unreadable> {
        let word = *self.words.get(self.at).ok_or(Unreadable)?;
        self.at += 1;
        Ok(word)
    }

    /// A length, which can be no more than the words left.
    fn length(&mut self) -> Result<u32, Unreadable> {
        let length = self.word()?;
        if length as usize > self.words.len() - self.at {
            return Err(Unreadable);
        }
        Ok(length)
    }

    fn table(&mut self) -> Result<Vec<u32>, Unreadable> {
        let length = self.length()? as usize;
        let table = self.words[self.at..self.at + length].to_vec();
        self.at += length;
        Ok(table)
    }

    fn text(&mut self) -> Result<String, Unreadable> {
        let length = self.word()? as usize;
        let words = length.div_ceil(4);
        if words > self.words.len() - self.at {
            return Err(Unreadable);
        }
        let bytes: Vec<u8> = self.words[self.at..self.at + words]
            .iter()
            .flat_map(|word| word.to_le_bytes())
            .take(length)
            .collect();
        self.at += words;
        String::from_utf8(bytes).map_err(|_| Unreadable)
    }

    fn flag(&mut self) -> Result<bool, Unreadable> {
        match self.word()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(Unreadable),
        }
    }

    /// What `Out::wide` wrote.
    fn wide(&mut self) -> Result<u64, Unreadable> {
        let [low, high] = [self.word()?, self.word()?].map(u32::to_le_bytes);
        let mut bytes = [0; 8];
        bytes[..4].copy_from_slice(&low);
        bytes[4..].copy_from_slice(&high);
        Ok(u64::from_le_bytes(bytes))
    }

    fn term(&mut self, nodes: u32) -> Result<Term, Unreadable> {
        let node = self.word()?;
        let start = self.word()?;
        if node == 0 || node > nodes {
            return Err(Unreadable);
        }
        Ok(Term(Id::from_word(node).ok_or(Unreadable)?, start))
    }

    fn member(&mut self) -> Result<Member, Unreadable> {
        let member = self.word()?;
        if member >= self.members {
            return Err(Unreadable);
        }
        Ok(Member(member))
    }

    fn target(&mut self) -> Result<Target, Unreadable> {
        let target = unpack_target(self.word()?);
        let fits = match target {
            Target::Own(member) => member.0 < self.members,
            Target::Imported(import) => import.0 < self.imports,
        };
        if fits { Ok(target) } else { Err(Unreadable) }
    }

    fn entry(&mut self, nodes: u32) -> Result<Entry, Unreadable> {
        let declaration = self.declaration(nodes)?;
        let count = self.length()?;
        let constructors = (0..count)
            .map(|_| self.member())
            .collect::<Result<Vec<_>, _>>()?;
        let height = self.word()?;
        let written = Written {
            declared: self.word()?,
            defined: self.word()?,
        };
        let stated = self.stated()?;
        Ok(Entry {
            declaration,
            constructors,
            height,
            written,
            stated,
        })
    }

    fn declaration(&mut self, nodes: u32) -> Result<Declaration, Unreadable> {
        Ok(match self.word()? {
            0 => Declaration::Declared {
                type_: self.term(nodes)?,
            },
            1 => Declaration::Definition {
                type_: self.term(nodes)?,
                body: self.term(nodes)?,
            },
            2 => {
                let type_ = self.term(nodes)?;
                let mark = self.word()?;
                if mark > 5 {
                    return Err(Unreadable);
                }
                let mark = crate::store::unpack_class(mark);
                let variadic = self.word()?.checked_sub(1);
                let polarities = Polarities(self.wide()?);
                let depth = match self.word()? {
                    0 => None,
                    word => Some(u8::try_from(word - 1).map_err(|_| Unreadable)?),
                };
                let word = self.word()?;
                if word > 3 {
                    return Err(Unreadable);
                }
                Declaration::External {
                    type_,
                    mark,
                    variadic,
                    polarities,
                    depth,
                    on_values: word & 1 == 1,
                    failed: (word & 2 == 2).then_some(crate::declaration::Failed(())),
                }
            }
            3 => Declaration::Former {
                type_: self.term(nodes)?,
                parameters: self.word()?,
                tag: match self.word()? {
                    0 => None,
                    1 => Some(TagWidth::U8),
                    2 => Some(TagWidth::U16),
                    3 => Some(TagWidth::U32),
                    4 => Some(TagWidth::U64),
                    _ => return Err(Unreadable),
                },
            },
            4 => Declaration::Constructor {
                type_: self.term(nodes)?,
                former: self.member()?,
                number: ConstructorNumber(self.word()?),
                name: match self.word()? {
                    0 => None,
                    word if word <= self.names => luminus_structures::Name::from_word(word),
                    _ => return Err(Unreadable),
                },
            },
            5 => Declaration::StaticCell {
                type_: self.term(nodes)?,
                call: self.term(nodes)?,
            },
            _ => return Err(Unreadable),
        })
    }

    fn stated(&mut self) -> Result<Stated, Unreadable> {
        let acts = match NonZeroU32::new(self.word()?) {
            None => Acts::No,
            Some(rank) => Acts::Yes { rank },
        };
        let termination = match self.word()? {
            0 => None,
            1 => {
                let closed = self.word()?;
                let count = self.length()?;
                let order = (0..count)
                    .map(|_| match (self.word()?, self.word()?) {
                        (0, position) => Ok(Measure::Parameter(position)),
                        (1, rank) => Ok(Measure::Rank(rank)),
                        _ => Err(Unreadable),
                    })
                    .collect::<Result<Box<[_]>, _>>()?;
                let count = self.length()?;
                let holds = (0..count)
                    .map(|_| {
                        let at = self.table()?.into_boxed_slice();
                        let through = match self.word()? {
                            0 => None,
                            1 => Some((self.target()?, self.table()?.into_boxed_slice())),
                            _ => return Err(Unreadable),
                        };
                        Ok(Holds { at, through })
                    })
                    .collect::<Result<Box<[_]>, _>>()?;
                Some(Termination {
                    closed,
                    order,
                    holds,
                })
            }
            _ => return Err(Unreadable),
        };
        let known = match self.word()? {
            0 => None,
            1 => Some(self.known()?),
            _ => return Err(Unreadable),
        };
        let gives_proof = self.flag()?;
        let budget = NonZeroU64::new(self.wide()?);
        let only_when_closed = self.flag()?;
        let names_no_value = self.flag()?;
        let count = self.length()?;
        let logs = (0..count)
            .map(|_| {
                Ok(Log {
                    binder: self.word()?,
                    monoid: self.target()?,
                })
            })
            .collect::<Result<Box<[_]>, _>>()?;
        Ok(Stated {
            acts,
            termination,
            known,
            gives_proof,
            budget,
            only_when_closed,
            names_no_value,
            logs,
        })
    }

    fn judgment(&mut self) -> Result<Judgment, Unreadable> {
        JUDGMENTS
            .get(self.word()? as usize)
            .copied()
            .ok_or(Unreadable)
    }

    // tidy(decides known_quotient): the role read back from the bytes of a block
    fn known(&mut self) -> Result<Known, Unreadable> {
        Ok(match self.word()? {
            0 => Known::Unit,
            1 => Known::Empty,
            2 => Known::Equal {
                unit: self.target()?,
                empty: self.target()?,
            },
            3 => Known::Equivalent,
            4 => Known::Quotient {
                equivalent: self.target()?,
            },
            5 => Known::Judged(self.judgment()?),
            6 => Known::Instance {
                judgment: self.judgment()?,
                former: self.target()?,
            },
            7 => Known::Depth {
                natural: self.target()?,
            },
            8 => Known::Nodes {
                natural: self.target()?,
            },
            49 => Known::Obligations {
                list: self.target()?,
            },
            9 => {
                let table = match self.word()? {
                    0 => None,
                    1 => Some(Laid::Byte),
                    2 => Some(Laid::Address),
                    3 => Some(Laid::Array),
                    4 => Some(Laid::Unaligned),
                    5 => Some(Laid::Float),
                    6 => Some(Laid::Vector {
                        count: self.target()?,
                    }),
                    _ => return Err(Unreadable),
                };
                let memory = match self.word()? {
                    0 => None,
                    1 => Some(Memory::Pointer),
                    2 => Some(Memory::Access),
                    3 => Some(Memory::Shell),
                    _ => return Err(Unreadable),
                };
                let cells = match self.word()? {
                    0 => None,
                    1 => Some([self.target()?, self.target()?]),
                    _ => return Err(Unreadable),
                };
                Known::Former {
                    table,
                    memory,
                    cells,
                }
            }
            10 => Known::Allocates,
            11 => Known::StaticAddress,
            12 => Known::AtOffset,
            13 => Known::Outer,
            14 => Known::Packing {
                packs: self.flag()?,
                unaligned: self.target()?,
            },
            15 => Known::FromBits {
                bits_of: self.target()?,
            },
            16 => Known::Layout,
            17 => Known::Rep {
                layout: self.target()?,
            },
            18 => Known::RepWord {
                word: *REP_WORDS.get(self.word()? as usize).ok_or(Unreadable)?,
                rep: self.target()?,
            },
            19 => Known::Computes {
                equal: self.target()?,
            },
            20 => Known::Gives,
            21 => Known::Natural,
            22 => Known::Integer {
                natural: self.target()?,
            },
            23 => Known::List,
            24 => Known::Content,
            62 => Known::ListFunction {
                function: match self.word()? {
                    0 => ListFunction::Take,
                    1 => ListFunction::Drop,
                    2 => ListFunction::Length,
                    3 => ListFunction::Replicate,
                    _ => return Err(Unreadable),
                },
                list: self.target()?,
                natural: self.target()?,
            },
            59 => Known::Whole,
            60 => Known::SizeOf,
            26 => Known::ArrayLength,
            27 => Known::Frame,
            28 => Known::EndCell,
            29 => Known::Held,
            30 => Known::Sign,
            31 => Known::Width,
            32 => Known::FixedInteger {
                sign: self.target()?,
                width: self.target()?,
            },
            33 => Known::Part,
            34 => Known::Rational,
            35 => Known::Fraction {
                of: self.target()?,
                top: self.target()?,
                bottom: self.target()?,
                signed: self.flag()?,
            },
            36 => Known::FractionLaw {
                law: match self.word()? {
                    0 => FractionLaw::BottomPositive,
                    1 => FractionLaw::TopPositive,
                    2 => FractionLaw::KeepsRatio { above: false },
                    3 => FractionLaw::KeepsRatio { above: true },
                    4 => FractionLaw::OneSpelling,
                    _ => return Err(Unreadable),
                },
                of: self.target()?,
            },
            37 => Known::Operation {
                operation: self.operation()?,
                of: self.target()?,
            },
            38 => Known::NumberOf {
                number: match self.word()? {
                    0 => NumberOf::Natural {
                        fixed: self.target()?,
                    },
                    1 => NumberOf::Integer {
                        fixed: self.target()?,
                    },
                    2 => NumberOf::Bits,
                    _ => return Err(Unreadable),
                },
                of: self.target()?,
            },
            39 => Known::View,
            40 => Known::ViewOf {
                view: self.target()?,
                former: self.target()?,
            },
            41 => Known::Opened,
            42 => Known::Instruction(match self.word()? {
                0 => Instruction::Resolution,
                1 => Instruction::Atomic,
                OBSERVATION => Instruction::Observation,
                word => Instruction::Sequential {
                    at: u8::try_from(word - 2).map_err(|_| Unreadable)?,
                },
            }),
            43 => Known::Lane,
            44 => Known::VectorLiteral,
            45 => Known::Fractional,
            46 => Known::Retype,
            61 => Known::WithAddress,
            47 => Known::Divisible,
            48 => Known::Shelled,
            50 => Known::StaticCell,
            51 => Known::Effects,
            58 => Known::Progressed,
            52 => Known::Event,
            53 => Known::Exited,
            54 => Known::Result,
            55 => Known::Mask {
                first: self.target()?,
                bound: self.target()?,
            },
            56 => Known::Device,
            57 => Known::Waited {
                obligations: self.target()?,
            },
            _ => return Err(Unreadable),
        })
    }

    fn operation(&mut self) -> Result<Operation, Unreadable> {
        Ok(match self.word()? {
            0 => Operation::Sum,
            1 => Operation::Difference,
            2 => Operation::SignedDifference {
                integer: self.target()?,
            },
            3 => Operation::Negation,
            4 => Operation::Product {
                sum: self.target()?,
            },
            5 => Operation::Half,
            6 => Operation::Quotient,
            7 => Operation::Remainder,
            8 => Operation::FlooredQuotient,
            9 => Operation::Modulo,
            10 => Operation::Minimum,
            11 => Operation::Maximum,
            12 => Operation::Inverse,
            13 => Operation::PowerOfTwo {
                sum: self.target()?,
            },
            14 => Operation::QuotientCount,
            15 => Operation::RemainderCount,
            16 => Operation::LessOrEqual {
                unit: self.target()?,
                empty: self.target()?,
            },
            17 => Operation::Less,
            _ => return Err(Unreadable),
        })
    }
}
